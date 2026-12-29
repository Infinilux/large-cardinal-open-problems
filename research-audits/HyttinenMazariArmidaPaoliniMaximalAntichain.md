# A maximum-size antichain below purity in the lattice of abelian-group AECs

**Status:** paper proof for independent review. Hyttinen–Mazari-Armida–Paolini, [*The lattice of abstract elementary classes of modules*, arXiv:2608.19548v1](https://arxiv.org/html/2608.19548v1#S5.SS1), Question 5.2, ask whether the lattice $\mathscr L^1_{\mathbb Z}$ below ordinary purity contains an antichain of size $2^{2^{\aleph_0}}$, the largest possible size by their Proposition 4.3. Immediately after Proposition 5.3 they also ask whether it has an uncountable strictly increasing chain. Both answers are yes. In fact the lattice contains an order-embedded copy of the entire power set of a continuum-sized set.

## Construction

Fix a prime $p$, and write $P$ for the set of other primes. Choose an almost disjoint family $\mathcal F$ of infinite subsets of $P$ with $|\mathcal F|=2^{\aleph_0}$; for example identify $P$ with the finite binary strings and use the sets of initial segments of all infinite binary sequences. For an element $a$ of an abelian group $A$, define its other-prime divisibility profile by
$$
d_A(a)=\{q\in P:a\in qA\}.
$$
For each $\mathcal S\subseteq\mathcal F$, declare $A\preccurlyeq_{\mathcal S} B$ if $A$ is a subgroup of $B$ and:
1. $d_A(a)=d_B(a)$ for every $a\in A$;
2. if $a\in A$ and $d_A(a)\in\mathcal S$, then $a\in pA$ iff $a\in pB$.

The two clauses are isomorphism-invariant, and pure inclusions satisfy both, since purity reflects each single divisibility assertion. Thus every direct-summand inclusion is strong, and the relation is weaker than purity.

**The AEC axioms.** Transitivity is immediate from profile invariance along consecutive inclusions and, on the selected profiles, invariance of the $p$ assertion. For coherence, if $A\subseteq B\subseteq C$ and $A,B$ are strong in $C$, then they have the same profiles on $A$ as $C$ and are both correct about $p$-divisibility there whenever those profiles belong to $\mathcal S$. Indeed, even if only $A$ is assumed strong in $C$, inclusions and monotonicity imply the same assertions between $A$ and $B$. For a strong increasing chain $(A_i)$, take its union $A$. If $a\in A_i$ becomes $q$-divisible in $A$, a witness belongs to some $A_j$ with $j\ge i$, so it was already $q$-divisible at stage $i$. This uses existence of a witness separately for each prime, not a common stage for all the primes. Hence the whole profile of each $a$ in the union is the old one. For a profile in $\mathcal S$, apply exactly the same argument to $p$. Thus each $A_i$ is strong in $A$. If all $A_i$ are strong in a common $C$, the union has correct profiles and the required $p$-reflection in $C$, again by using any stage containing the parameter; this is smoothness. Finally the usual countable downward Löwenheim–Skolem bound for pure subgroups supplies a subgroup of size at most $|X|+\aleph_0$ strong in a given $B$ and containing any prescribed $X\subseteq B$. These are all the AEC conditions. Consequently $\preccurlyeq_{\mathcal S}\in\mathscr L^1_{\mathbb Z}$.

## The entire power set is embedded

For each $D\in\mathcal F$, put
$$
A_D=\mathbb Z[1/q:q\in D],\qquad B_D=p^{-1}A_D\subseteq\mathbb Q
$$
viewed as additive subgroups. Since $p$ and every $q\in P$ are relatively prime, passing from $A_D$ to $B_D$ does not change $q$-divisibility on $A_D$. Explicitly, if $a\in A_D$ and $a=q t/p$ for some $t\in A_D$, then $pa=qt$ and Bézout gives $a\in qA_D$. The converse is immediate. Every $a\in A_D$ is $p$-divisible in $B_D$. If $a\ne0$, write it as a reduced fraction with denominator supported on $D$. Its $P$-profile is $D$ together with at most finitely many primes dividing its numerator, and so its profile can equal a member of $\mathcal F$ only if it equals $D$ (otherwise those two infinite members of the almost disjoint family would have infinite intersection). The zero element cannot witness failed $p$-reflection. Finally, $1$ has profile $D$ and is not $p$-divisible in $A_D$. Consequently
$$
A_D\preccurlyeq_{\mathcal S} B_D\quad\Longleftrightarrow\quad D\notin\mathcal S .
$$

Adding members to $\mathcal S$ makes the strong-submodel relation smaller. Conversely if $\mathcal S\not\subseteq\mathcal T$, any $D\in\mathcal S\setminus\mathcal T$ gives a pair admitted by $\preccurlyeq_{\mathcal T}$ and forbidden by $\preccurlyeq_{\mathcal S}$. Since the lattice orders relations by reverse inclusion, $\mathcal S\mapsto\preccurlyeq_{\mathcal S}$ is an order embedding of $(\mathcal P(\mathcal F),\subseteq)$. We claim only order embedding, not preservation of lattice meets.

For the antichain, partition $\mathcal F$ into continuum many disjoint pairs and choose one member of every pair in all $2^{2^{\aleph_0}}$ possible ways. Each choice is incomparable with any other under inclusion. For the chain fix an enumeration of $\mathcal F$ and take its distinct initial segments of all lengths less than $2^{\aleph_0}$. The antichain is of maximum size by the source's bound. This answers Question 5.2 and the uncountable-chain question after Proposition 5.3.

## Sharp length bound for well-ordered chains

In fact the entire order below purity embeds into a power-set order on at most continuum many coordinates. Let \(\preccurlyeq,\preccurlyeq'\) both lie below purity. To prove containment of \(\preccurlyeq\) in \(\preccurlyeq'\), it suffices to check countable pairs. Indeed, fix \(A\preccurlyeq B\). The countable pure subgroups \(B_0\) of \(B\) such that \(A_0=A\cap B_0\) is pure in \(A\) cover \(B\) and form a directed system: starting with any countable subset of \(B\), alternately take a countable pure hull in \(B\) and add a countable pure hull in \(A\) of its intersection with \(A\), then take the union. Coherence gives \(A_0\preccurlyeq B_0\), because \(A_0\) is pure in \(A\), \(A\preccurlyeq B\), and \(B_0\) is pure in \(B\). The countable-pair hypothesis gives \(A_0\preccurlyeq' B_0\preccurlyeq' B\). For nested members of the directed system, the corresponding \(A_0\)'s nest purely (by coherence of purity inside \(A\)), hence also strongly for \(\preccurlyeq'\). Smoothness for directed unions gives \(A\preccurlyeq' B\).

There are at most continuum many isomorphism types of countable subgroup pairs, so the table of forbidden countable pairs is an order embedding of the reverse-inclusion order into a power set on at most continuum many coordinates. A strictly increasing well-ordered chain in that power set has at most continuum many members, since each successor step adds a distinct coordinate. The constructed chain therefore has maximum possible well-ordered cardinality. This does not give an upper bound of continuum on chains that are not well-ordered.

## Variation over unique factorization domains

The same proof works for any commutative unique factorization domain $R$ with an infinite set of $\kappa$ pairwise nonassociate primes, separating out one prime $p$ and using the other $q$'s as scalar divisibility tests on all $R$-modules. Use the extended LS bound $|R|+\aleph_0$ for pure submodules. For the witnesses use the same localizations $R[1/q:q\in D]$ and their $p^{-1}$ multiples. If $pa=qt$ then $q\mid a$ in the localization because a prime element $q$ is still prime unless inverted, and is not associate to $p$. A nonzero numerator has only finitely many prime factors. For the profile family of size $2^\kappa$, take $\kappa$ many disjoint pairs of countably infinite blocks of primes and for each pair select one entire block; any two distinct selections have infinite differences in both directions, which is all that the isolation argument needs. This embeds $\mathcal P(2^\kappa)$ and gives an antichain of size $2^{2^\kappa}$. In particular it also attains the source's upper bound whenever $\kappa=|R|$.

## Provenance and scope

The authors’ Lemma 5.1 varies the set of primes whose divisibility is reflected, giving a continuum-sized antichain. Here all but one prime form a fixed profile invariant, and membership in an arbitrary collection of those profiles determines when the last prime is tested. This distinction gives the full power-set-sized antichain. The argument does not require that the resulting relations admit a uniform first-order pp presentation or satisfy amalgamation; neither is part of Question 5.2. The exact transfinite order embedding is independent of the Galois-type results in the accompanying note.
