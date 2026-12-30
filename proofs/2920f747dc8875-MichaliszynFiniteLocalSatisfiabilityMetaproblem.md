# The finite local satisfiability metaproblem is undecidable

**Paper proof for review.** This answers the finite satisfiability question in §4 of Jakub Michaliszyn, [*Decidability of Elementary Modal Logics is Undecidable*, arXiv:2611.11199v1](https://arxiv.org/html/2611.11199v1#S4). The original paper proves undecidability of the corresponding metaproblem for unrestricted local satisfiability. We prove it for finite local satisfiability, using the same frame conditions and a different computability argument. We do not address the global-satisfiability question.

**Theorem.** There is no algorithm that takes an equality-free universal first-order sentence $\Psi$ over one binary relation $R$ and decides whether finite local modal satisfiability over $\Psi$-frames is decidable. Here finite local satisfiability means satisfiability at a point of some finite Kripke model with a $\Psi$-frame.

## 1. The two tiling cases needed

For a finite nonempty domino system $D$ use Michaliszyn's effective construction of a universal frame condition $\Phi_D$ with equality (§3.2–3.3), followed by his equality-positive rewriting and twin elimination (§3.6) to obtain the equality-free universal $\Psi_D$. The following two implications suffice:
$$
\begin{array}{ll}
D\text{ cannot tile }\mathbb Z^2 &\Longrightarrow \mathrm{FinSAT}(\Psi_D)\text{ is decidable};\\
D\text{ has a doubly periodic tiling} &\Longrightarrow \mathrm{FinSAT}(\Psi_D)\text{ is undecidable}.
\end{array}
$$
A tiling of $\mathbb N^2$ provides tilings of arbitrarily large squares, and these yield a tiling of $\mathbb Z^2$ by compactness, so absence of a plane tiling is equivalent to absence of a quadrant tiling. For such a $D$, Michaliszyn's Proposition 6 proves both decidability and the finite model property over $\Phi_D$. Hence $\mathrm{FinSAT}(\Phi_D)=\mathrm{SAT}(\Phi_D)$ is decidable. The equality-elimination translation preserves finite satisfiability in both directions, as checked in §4 below, so the first implication follows.

For the other implication, fix a doubly periodic $D$-tiling. For each input domino system $T$ we use the formula $\varphi_T$ of Michaliszyn's Appendix A, (16)–(20), and then replace every propositional variable $p$ with $\Diamond p$ to obtain $\widehat\varphi_T$. We will show
$$
\widehat\varphi_T\in\mathrm{FinSAT}(\Psi_D)
\quad\Longleftrightarrow\quad
T\text{ has a doubly periodic tiling of }\mathbb Z^2 .
$$

## 2. Extracting periods from any finite model

First suppose $\varphi_T$ holds at a point $w$ of a finite $\Phi_D$-model. We recall precisely the part of Appendix A needed for the finite argument. The closed formula $\gamma$ recognizes complete worlds. On such worlds, proper edges go either from a type-$B$ world to a type-$G$ world (a $U$-edge), or between two type-$G$ worlds (an $S$-edge). The root of $\varphi_T$ has three distinct proper complete successors, so by the two-successor bound (14) it has type $B$. The set $Z$ of its proper complete successors is nonempty, consists of type-$G$ worlds, and is $S$-closed by (11).

Every world of $Z$ has exactly one coordinate label $q_{ij}$ with $i,j$ taken modulo $3$, and exactly one $T$-tile label. This is the $\chi_T$ branch of the root box; the other branch would require three proper complete successors at a type-$G$ world. At $q_{ij}$, formula (17) requires two distinct proper complete successors with labels $q_{i+1,j}$ and $q_{i,j+1}$. They belong to $Z$. By (14) they are the only $S$-successors there, so these rules define total functions $h,v:Z\to Z$. For each $z$, the successor sets of $h(z)$ and $v(z)$ meet by (15). Their respective coordinate-label pairs are
$$(q_{i+2,j},q_{i+1,j+1})\quad\text{and}\quad(q_{i+1,j+1},q_{i,j+2}),$$
which have exactly one common label. Therefore $v(h(z))=h(v(z))$ throughout $Z$. The tile labels respect the horizontal and vertical rules of $T$ along $h$ and $v$ by (18)–(19).

Because $Z$ is finite, there are $a,b\geq0$ and $p,q>0$ with $h^{a+p}=h^a$ and $v^{b+q}=v^b$ as functions on $Z$: each sequence of powers takes values in the finite monoid of all self-maps. For any $z_0\in Z$, read the tile label of $h^{a+i}v^{b+j}(z_0)$ at $(i,j)\in\mathbb N^2$. Commutation makes the immediate moves obey the two tile rules. The two power identities give separate periods $p$ and $q$ from the start, so the rectangle of these periods extends to a valid doubly periodic plane tiling. This argument does not require $h,v$ to be injective on $Z$, or an embedded torus in the original model.

## 3. Making a finite model from periodic tilings

Suppose now that both $D$ and $T$ have doubly periodic tilings. Choose $N$ divisible by $3$ and by both axis periods of both tilings; take $N\geq3$. Use the finite torus $X=(\mathbb Z/N)^2$ in place of the quadrant in Lemma 7. The principal worlds are the torus points and a fresh root $b$. Give each a self-loop, let $b$ see every torus point, and give each torus point the two coordinate-increment successors. These successors are distinct and proper because $N\geq3$. Attach to every principal world its private auxiliary chain with $|D|$ edges, including the edge to the chain start.

Write $\tau$ for the chosen $D$-tiling of $(\mathbb Z/N)^2$ and put $\rho(i,j)=i+j$ in $\mathbb Z/N$. As in Lemma 7, set the color of ordered torus pairs to
$$ C(x,y)=\tau(\rho(x),\rho(y)). $$
Encode this by an edge from $x$ to the corresponding color position on the chain of $y$, which is never its first position. The root has no color edges. This specifies every edge of the frame.

Here are the checks of $\Phi_D$. Each auxiliary world is irreflexive and stays in its own (nonbranching and nonmerging) auxiliary chain. No chain has more than $|D|$ edges. The only full chain start seen by a principal world is its private start, and no start is shared. These give (1)–(6), so all and only the principal worlds are complete. The root has type $B$ and each torus world type $G$, and each ordered $G$-pair receives exactly one color, including diagonal pairs, proving (8)–(9) under the guard (7). The proper edges on complete worlds are exactly the root-to-grid and grid-successor edges; the root sees their whole $S$-closed region, giving (10)–(11). Every grid move advances $\rho$ by one modulo $N$. Thus propagation in the first argument of $C$ uses the horizontal $D$-rule and propagation in the second argument uses its vertical $D$-rule, including wraparound, proving (12)–(13). Finally each grid world has two $S$-successors, and their successor sets meet at the common opposite corner, giving (14)–(15).

Label the torus as in Appendix A from the chosen periodic $T$-tiling: use residues modulo $3$ for the coordinate variables, and that tiling for the tile variables. Residues remain valid at wraparound because $3$ divides $N$. Let the root marker hold only at $b$ and use three distinct torus points for the three exclusive witness patterns in $B_3$. Keep all propositional variables false on auxiliary worlds. This makes $\varphi_T$ true at $b$ by (16)–(20). It is a finite model over $\Phi_D$.

## 4. Equality elimination remains finite in both uses

Let $\Phi_D^+$ be the equality-positive rewriting with the same validating frames as $\Phi_D$, and let $\Psi_D$ replace each equality by equality of the two corresponding incoming and outgoing edge sets. These twin classes form a congruence, and quotienting a $\Psi_D$-frame by them gives a $\Phi_D^+$-frame, by Lemma 9(1). Any complete edge pullback of a $\Phi_D^+$-frame validates $\Psi_D$ by Lemma 9(2). Both constructions have their usual meaning on finite frames.

For the decidable side, Lemma 9(3) translates an arbitrary input formula using finitely many fresh markers, one for each possible valuation of its finitely many atoms. A finite $\Psi_D$-model gives a finite twin quotient, with each marker recording an atom valuation realized in that class. Conversely a finite $\Phi_D^+$-model of the translation is replaced by at most $2^s$ copies per marked world, where $s$ is the number of input atoms, with all edges pulled back by the copy projection. Unmarked worlds are first deleted; this preserves the translated truth at marked points, since every translated diamond explicitly asks for a marked successor. Universality preserves $\Phi_D^+$ under that restriction. Thus the translation preserves satisfiability over *finite* frames in both directions.

For undecidability we use the paper's restricted $\Diamond p$ substitution. From a finite $\Psi_D$-model of $\widehat\varphi_T$, pass to the finite twin quotient and let an original variable $p$ hold on a quotient class iff $\Diamond p$ holds in the class before quotienting. This is well-defined because twins have identical successors. The quotient map is onto and both preserves and reflects edges, so induction on modal formulas gives $\varphi_T$ at the quotient root. By §2, $T$ has a doubly periodic tiling. Conversely, in the finite model of §3 each principal world is the unique predecessor of its private chain start. Move each atom valuation from its principal world to that start. Under the moved valuation $\Diamond p$ has the old value of $p$ at every world, including on auxiliary worlds. The finite frame already satisfies $\Psi_D$ by the identity case of Lemma 9(2). Thus the moved valuation satisfies $\widehat\varphi_T$ at $b$, completing the equivalence.

## 5. The separation argument

By [Gurevich–Koryakov, *Remarks on Berger's Paper on the Domino Problem*, Theorem 1](https://web.eecs.umich.edu/~gurevich/Opera/16en.pdf#page=1), finite Wang tile sets with a doubly periodic tiling and finite Wang tile sets with no plane tiling are recursively inseparable. In particular the periodic domino problem is undecidable. Wang tile sets are a special case of the paper's domino systems via the matching-color adjacency tables, so this incomputability applies to the reduction in §§2–4. For every fixed periodic-tileable $D$, finite local satisfiability over $\Psi_D$ is therefore undecidable.

If a metaproblem algorithm existed, apply it to the computably obtained $\Psi_D$. The answer “decidable” would contain all non-tileable $D$ and exclude all periodic-tileable $D$, a recursive separator forbidden by Gurevich–Koryakov. Nothing needs to be decided about aperiodic-tileable base systems for this conclusion.
