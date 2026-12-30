# Finite tameness of pp-selected module embeddings, and exact instability below purity

**Status:** paper proof for independent review. Source: Tapani Hyttinen, Marcos Mazari-Armida, and Gianluca Paolini, [*The lattice of abstract elementary classes of modules*](https://arxiv.org/abs/2608.19548), v1, 20 August 2026. The author's publication list marks the paper as submitted. The results below give both missing answers to [Question 4.19](https://arxiv.org/html/2608.19548v1#S4), and answer the separate stability question in [Remark 5.6](https://arxiv.org/html/2608.19548v1#S5). The authors already proved stability in Corollary 4.41; we do not claim here that their sharper cardinal-by-cardinal hypothesis in Lemma 4.17 has been recovered.

## 1. Statement of the result for positive primitive formulas

Fix a unital ring $R$ and a set $\Sigma$ of first-order positive primitive (pp) formulas in its left-module language. Write $M\leq_\Sigma N$ when $M$ is a submodule of $N$ and the two modules agree on all formulas of $\Sigma$ with parameters from $M$. The source's Proposition 4.4 gives the abstract elementary class (AEC) of all $R$-modules under this relation. The class need not have amalgamation. Nonetheless, distinct Galois types over a model differ on a **finite subset of its elements**, as in the precise Definition 2.19 of the source. Moreover, for tuples of any fixed set length, the types differ on a finite set of coordinates and a finite set of parameters. This is a statement over subsets, not a claim that a finite strong submodel containing an arbitrary such subset exists.

We use the Galois-type convention of Definition 2.17. An atomic equivalence between two pointed structures over a parameter set $X$ is given by strong embeddings into a third structure, agreeing on $X$ and on the tuple. Galois type equality is the finite transitive closure of this equivalence step. The argument will show that every such finite chain compresses to at most two atomic steps. This bound is important: otherwise an ultraproduct of chains of locally unbounded length need not yield a finite chain.

## 2. Atomic equivalence and two-step compression

Each $\varphi\in\Sigma$ can be written
$$
\varphi(\bar x)=\exists\bar y\,(H\bar y=K\bar x)
$$
with matrices over $R$. Write $r$ for the number of equations, $l$ for the length of $\bar y$, and $s$ for the length of $\bar x$. The maps given by the matrices are additive; this is all that is used, even if $R$ is not commutative.

For pointed $B,C$ over $X$ first ask whether the linear equation diagrams on their distinguished tuples and $X$ agree. If not, there is no atomic equivalence. If they agree, canonically identify the submodules they generate and call the identified submodule $D$. In particular, each ambient extending the pointed interface has an identified copy of $D$. For an ambient module $M$ and the current formula set
$$
U_M= H M^l\cap D^r,\qquad
W_M=(H M^l+K M^s)\cap D^r.
$$
An atomic equivalence exists if and only if for every $\varphi\in\Sigma$ one has
$$
U_C\cap W_B\subseteq U_B
\quad\text{and}\quad
U_B\cap W_C\subseteq U_C.                                  \tag{1}
$$

Indeed, take the module pushout $P=(B\oplus C)/\{(d,-d):d\in D\}$, into which each side embeds injectively. If $P\models\varphi(\bar b_0)$ for $\bar b_0\in B^s$, choose lifts $(\bar b,\bar c)$ of witnesses. There is $\bar d\in D^r$ with $H\bar b-K\bar b_0=\bar d$ and $H\bar c=-\bar d$. Thus $\bar d\in U_C\cap W_B$. When $\bar d\in U_B$, subtract a witness for $\bar d$ from $\bar b$ to see that $B\models\varphi(\bar b_0)$. Conversely, if $\bar d\in (U_C\cap W_B)\setminus U_B$, write $\bar d=H\bar b-K\bar b_0$ (the sign can be absorbed because the matrix images are additive groups), and choose $H\bar c=-\bar d$. These witnesses force $\varphi(\bar b_0)$ in the pushout, although it is false in $B$: if it were true, subtracting its witness would put $\bar d$ in $U_B$. Every module amalgam agreeing on $D$ receives a homomorphism from $P$, preserving pp truth, so no such amalgam can be strong in this case. The test for the other side is symmetric. If (1) holds, the pushout itself is a strong amalgam. Identification of the distinguished tuple and $X$ is equivalent to agreement on $D$, as used here.

Now consider a finite chain of atomic steps
$$
M_0\ E^{\mathrm{at}}\ M_1\ E^{\mathrm{at}}\ \cdots\ E^{\mathrm{at}}\ M_k
$$
over the same $X$, with the corresponding marked tuple in each $M_i$. Identify the pointed interfaces with the same $D$: this is possible since every edge preserves the linear equation diagram. Take $M=\prod_{i\le k}M_i$ with the diagonal copy of $D$ and coordinatewise marked tuple. Coordinatewise solving gives, formula by formula,
$$
U_M=\bigcap_{i\le k}U_{M_i},
\qquad W_M=\bigcap_{i\le k}W_{M_i}.
$$
If $\bar d\in U_{M_0}\cap W_M$, condition (1) for consecutive edges propagates membership in $U_{M_i}$ forward: at each step $\bar d$ belongs to the next $W_{M_i}$ already. Hence $\bar d\in U_M$. The reverse inclusion required for the edge between $M_0$ and $M$ holds since $U_M\subseteq U_{M_0}$. Propagating backward similarly proves the edge between $M$ and $M_k$. By (1) this gives the desired two-step chain.

## 3. Compactness for Galois types

Let $\bar b$ in $B$ and $\bar c$ in $C$ be pointed tuples of a fixed set length $J$, and let $X$ be a common parameter set (in particular $X$ may be a common strong submodel). Suppose that the Galois types agree after restricting the parameters to any finite $X_0\subseteq X$ and the tuples to any finite $J_0\subseteq J$. Choose a two-step chain and its two strong amalgams for each index $i=(X_0,J_0)$ by the preceding section. Let $\mathcal U$ be an ultrafilter on the set of these indices extending the filter of cones requiring any prescribed finite sets of parameters and coordinates.

Take the ultraproducts of the two amalgams, and of the intermediate modules. Strong embeddings remain strong: one may view each as an elementary assertion in a diagram with functions, namely injectivity, linearity and reflection of each first-order formula in $\Sigma$, and apply Łoś's theorem to each assertion. The diagonal embeddings of the original endpoint modules into their ultrapowers are elementary and hence strong as well.

For clarity, each parameter $x\in X$ in the intermediate model is represented by the indexed function equal to the labeled $x$ whenever $x\in X_0$, and zero elsewhere. Both adjacent pairs of maps agree on it in their respective amalgam ultraproducts, since its membership cone is in $\mathcal U$. For each tuple coordinate $j\in J$, likewise use the intermediate tuple entry on the indices with $j\in J_0$ and zero elsewhere. In each ultraproduct edge the two marked entries are identified because the corresponding cone is in $\mathcal U$. The common parameters are embedded injectively, and renaming their images gives the standard convention that they are fixed pointwise. These two edges now show equality of the unrestricted Galois types. This argument applies to all set lengths; when only 1-types are requested we can hold $J$ fixed as a singleton throughout.

Thus the finite tameness clause of Question 4.19 holds; stability itself is already Corollary 4.41 of the source. The exact bound of Lemma 4.17 is not asserted here.

## 4. The amalgamation counterexample to Question 4.19

Take $R=\mathbb Z$, prime $p$, and $\Sigma=\{\varphi\}$ where $\varphi(x)=\exists y\,(p^2y=px)$. Let $A=C_p$ be generated by $a$, and include $A$ into $B=C_{p^2}$ via $a=pb$ and into $C=C_{p^3}$ via $a=p^2c$, with $b,c$ chosen generators. Every element of $A$ satisfies $\varphi$ (take $y=0$), so both embeddings are strong. But in any putative amalgam $p b=p^2 c$, forcing $\varphi(b)$, which fails in $B$. Thus the relation need not have the amalgamation property even for one unary pp test.

In fact for a single scalar divisibility test $\exists y\,(u y=v x)$ over $\mathbb Z$ with positive integers $u,v$, there is an exact criterion: its AEC has amalgamation iff no prime $p\mid u$ satisfies $0<\nu_p(v)<\nu_p(u)$. To see failure if such $p$ exists, put $e=\nu_p(u)$, $d=\nu_p(v)$. On $p$-groups the test is equivalent to $\exists y\,(p^e y=p^d x)$, since the remaining unit factors act as automorphisms. Over $A=C_p$ take $B=C_{p^{d+1}}$ and $C=C_{p^{e+1}}$ with the generator of $A$ mapped to $p^d b$ and $p^e c$, respectively. The previous contradiction applies. In an arbitrary amalgam, unit factors cause no difficulty because the images of the marked $p$-primary generators remain $p$-primary and their unit inverses already exist in the cyclic subgroups. For the converse write $u=u_0u_1$, where $u_0$ is the product of the full prime powers of $u$ for primes not dividing $v$. Under the stated hypothesis $\gcd(u_0,v)=1$ and $u_1\mid v$. In any abelian group $M$, $u_0M\cap u_1M=uM$ by Bézout, so $vx\in uM$ iff $x\in u_0M$. This usual one-divisor test is pleasant in the sense of Definition 4.6 of the source (or apply the direct pushout proof to $H=(u_0),K=(1)$). Thus it has amalgamation by Lemma 4.9.

## 5. Exact local and global spectra in Remark 5.6

The source's non-positive-syntactic relation $\preceq$ from Theorem 5.5 requires, for subgroups $A\subseteq B$, that for each infinite-order $a\in A$ and every positive integer $u$, $a\in u B$ iff $a\in u A$. It gives an AEC; Remark 5.6 leaves its stability open. For every infinite $\lambda$, the maximum number of Galois 1-types over a base of size $\lambda$ is exactly $2^\lambda$, so the AEC is unstable in every cardinal. The maximum number of such types realized in a single ambient model over a single base is exactly $\lambda^{\aleph_0}$. The AEC is finitely tame despite this global instability.

First, if $A$ contains an infinite-order element $z$ and $A\preceq B$, the divisibility requirement automatically extends to torsion elements: if a torsion $a\in A$ belongs to $u B$, then $a+u z$ also belongs to $uB$ and has infinite order, so it belongs to $uA$ and hence $a\in uA$. In abelian groups preservation of elementwise divisibility is purity, by diagonalization of finite integer matrices (Smith normal form). Conversely any pure inclusion is strong. Thus a strong embedding with non-torsion domain is exactly a pure embedding.

Over a non-torsion base, every ambient of a type or intermediate in a chain contains an infinite-order parameter. Likewise, for types of infinite-order points over a torsion base, every such module contains the infinite-order point. In either case all embeddings in the chain are pure, and the Galois type is exactly the full first-order pp type over the base. For the converse from pp equality, note that it identifies the pointed interfaces and all the sets $U_M$ for $\Sigma$ equal to all first-order pp formulas: membership of each element of $D^r$ in $H M^l$ is itself a pp assertion in the marked variable and finitely many base parameters. By (1) the pointed pushout gives pure embeddings. Parameter-only pp assertions are included (conjoin the marked variable's equation $x=x$ if necessary). Over a torsion base for a torsion point, pass to the ambient's torsion subgroup: it contains all parameters and the point and is strong in the ambient vacuously. Two such pointed torsion modules with the same linear equation diagram have a torsion-group amalgam over their identified interface, given by the pushout: the pushout remains torsion and both embeddings are automatically strong. Thus these types are precisely the linear equation diagrams. Finite-order points cannot become infinite-order points under any atomic step. This proves finite tameness: a distinguishing pp formula uses finitely many parameters; for a non-torsion base include one infinite-order parameter to keep every intermediate non-torsion. Linear equation distinctions for torsion points already use finitely many parameters.

For the global lower bound fix a prime $p$ and $A=\bigoplus_{i<\lambda}C_p a_i$. For every $S\subseteq\lambda$ take
$$
B_S=\left(A\oplus \mathbb Z t\oplus\bigoplus_{i\in S}\mathbb Z y_i\right)
       \big/\langle p y_i-t-a_i:i\in S\rangle.
$$
The subgroup $A$ injects since a finite linear combination of the relators with zero $y_i$ coordinates has all coefficients zero. The inclusion is strong vacuously. The point $t+a_i$ has infinite order, as witnessed by the homomorphism to $\mathbb Z$ taking $t$ to $p$, each $y_i$ to $1$ and $A$ to $0$. Modulo $pB_S$ the only relations among $t,a_i$ are $t+a_i=0$ for $i\in S$, and for $i\notin S$ the $a_i$ coordinate is untouched. Thus $t+a_i$ is $p$-divisible exactly when $i\in S$. This property is preserved and reflected along the entire Galois equivalence chain, giving $2^\lambda$ distinct 1-types. The opposite bound follows by Löwenheim–Skolem: every type has a representative in a strong submodel of size $\lambda$ containing $A$ and its marked point. There are at most $2^\lambda$ such pointed structures up to isomorphism over the fixed $A$, by relabeling them on a fixed reserve of $\lambda$ elements and encoding addition and the point. The LS number is $\aleph_0$ since usual pure subgroups are strong.

For the local upper bound, in a fixed ambient $B$ choose an ordinary pure subgroup $\widehat A$ of size $\lambda$ containing $A$. The number of pp 1-types realized in $B$ over $\widehat A$ is at most $\lambda^{\aleph_0}$ (the source's Proposition 4.16, using $\widehat A\leq_{\rm pp}B$). Restriction and the type characterization above give the same bound for infinite-order points or a non-torsion base in the new AEC. For torsion points over a torsion base there are at most $\lambda$ distinct linear equation diagrams: they are determined by the positive generator $d$ of $\{k\in\mathbb Z:k b\in A\}$ and the value $db\in A$.

For the matching local lower bound, let $(p_n)_{n<\omega}$ be distinct primes, and take $A=\bigoplus_{n<\omega,\alpha<\lambda}C_{p_n}a_{n,\alpha}$. Form a single extension $B$ by adjoining independent integer generators $t_\eta$ and $y_{\eta,n}$ for $\eta\in\lambda^\omega$, $n<\omega$, subject to
$$
p_n y_{\eta,n}=t_\eta+a_{n,\eta(n)}.
$$
Independent $y_{\eta,n}$ coordinates again ensure $A$ injects, and the inclusion is strong. The homomorphism to $\mathbb Q$ taking $A$ to $0$, each $t_\eta$ to $1$, and $y_{\eta,n}$ to $1/p_n$ shows that all $t_\eta+a_{n,\alpha}$ have infinite order. Modulo $p_nB$, the other prime components of $A$ vanish and all relators at $k\ne n$ solve for their independent $y_{\eta,k}$ coordinates (as $p_k$ is invertible mod $p_n$). The remaining relators are exactly $t_\eta+a_{n,\eta(n)}=0$, each with its own $t_\eta$ coordinate. It follows that $t_\eta+a_{n,\alpha}$ is $p_n$-divisible iff $\alpha=\eta(n)$. Thus one ambient realizes $\lambda^{\aleph_0}$ distinct marked types, proving sharpness.

## 6. Scope and precedence

For Question 4.19, the source asks whether Lemma 4.9 (amalgamation), Corollary 4.15 (finite-subset tameness) and Lemma 4.17 (stability) persist for arbitrary first-order pp sets. The results above answer the first two in the negative and positive respectively; stability itself is the source's existing Corollary 4.41, not a novelty claim. The precise sufficient cardinal condition in Lemma 4.17 is not decided here. Remark 5.6 concerns a different, non-positive-syntactic relation; in particular, its strong instability does not contradict Corollary 4.41. Almost stability where $\lambda^{\aleph_0}=\lambda$ does not imply stability in the absence of amalgamation. No claim is made about arbitrary infinitary pp sets, about the algebraic ring characterization in Question 3.12, or about maximal antichains in Question 5.2.
