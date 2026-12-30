# A new family of finite PA lattices realized by elementary end extensions

Source: Athar Abdul-Quader, [Every finite lattice is a substructure lattice of a model of PA](https://arxiv.org/abs/2612.27406), v2, §5, Questions 3 and 4. The main Theorem A establishes cofinal extensions of every countable nonstandard PA model realizing every finite lattice. Elementary end extensions remain subject to genuine obstructions; in particular the new paper's Theorem 8 disproves the sufficiency of an earlier ranked-lattice necessary condition.

The following is a positive subclass result for Q3 (countable base) and Q4, obtained by combining Theorem A with two older representation results. It does not answer either question for arbitrary finite lattices.

## 1. All finite lattices with a unique atom

Let $M$ be any countable model of PA. Let $L$ be a nontrivial finite lattice with a unique atom $a$, where an atom is an element immediately above the bottom. Each nonzero element is above an atom (finiteness), hence above $a$. Thus $L$ consists exactly of its bottom plus the interval $K=[a,1]$, and $L\cong 2\oplus K$ in the notation of [Abdul-Quader–Kossak, The lattice problem for models of PA](https://arxiv.org/abs/2406.06338), Theorem 22: this notation appends a new bottom to $K$.

First take $M$ nonstandard. Abdul-Quader Theorem A gives an elementary cofinal extension $N$ of $M$ such that $\operatorname{Lt}(N/M)\cong 2\oplus K$. By Schmerl (2004), Corollary 3.3, as quoted in the survey's Theorem 22, existence of any such elementary extension of a countable $M$ is equivalent to existence of an **almost minimal elementary end extension** with the same interstructure lattice. Thus a suitable elementary end extension exists for every countable nonstandard base.

For the standard model, take any countable nonstandard model of true arithmetic $T_A$ (compactness plus downward Löwenheim–Skolem). The preceding paragraph realizes $L$ there by an almost minimal elementary end extension. Apply Schmerl's transfer theorem (A) from [Substructure lattices and almost minimal end extensions of models of PA](https://doi.org/10.1002/malq.200310118), MLQ 50 (2004), 533–539: attainment of a finite lattice by almost minimal end extension in one model of a completion transfers to every countable model of that completion. Since the standard model is a countable model of $T_A$, it attains $L$ as well.

Hence for every countable $M\models\mathrm{PA}$ and every finite unique-atom lattice $L$, some elementary end extension $P$ of $M$ has $\operatorname{Lt}(P/M)\cong L$. In particular all three conditions in Question 4 hold for these lattices: apply the result to any countable model and to the standard model (which is the prime elementary submodel of each model of true arithmetic, so its interstructure lattice equals the entire substructure lattice of the extension). This includes nondistributive intervals $K$ of arbitrary finite shape.

## 2. Closure under arbitrary finite principal-filter doubling

For a finite lattice $L$ and $a\in L$, write
$$
L^{a}=\{(r,i)\in L\times\{0,1\}: i=0\text{ or }r\ge a\}
$$
ordered coordinatewise, as in the survey preceding Proposition 21. This is a sublattice: for two upper-layer elements, both meet and join are above $a$; for different layers, the meet lies in the lower layer and the join in the upper layer above $a$. The survey calls this the $a$-doubling extension.

The proof of Proposition 21 establishes the following general doubling lemma using Kossak–Schmerl, *The Structure of Models of Peano Arithmetic*, Theorem 4.3.2. If $M\prec_{\rm end}N$ and $\operatorname{Lt}(N/M)\cong L$ is finite, and $K$ is the intermediate model corresponding to $a\in L$, then there is $N'\succ_{\rm end}N$ with $\operatorname{Lt}(N'/M)\cong L^a$. Indeed, since the interval is finite, $K=M(t)$ for a single element $t$ (any finite collection of generators can be coded into one). Apply the quoted theorem to $M_0=\operatorname{Scl}(t)$, which is countable, to get the $M_0$-doubling of the lattice of substructures of $N$. Restricting to the substructures above $M$ yields the $K$-doubling because $M_0\vee M=K$. Importantly, this one-step assertion in the proof makes no distributivity assumption on $L$.

If $L$ is realizable as an interstructure lattice of an end extension of each countable $M$, fix $M$, take such an extension, apply the doubling lemma, and use transitivity of end extension. If desired the extensions can be kept countable: a finite interstructure lattice implies the top extension is finitely generated over the base, since otherwise the directed family of finitely generated subextensions would have no largest member in a finite lattice. It follows by finite induction that **every lattice obtained from any finite unique-atom lattice by finitely many arbitrary principal-filter doublings is realizable over every countable base**. This also solves Q4 for that whole class. For example, doubling at the bottom gives $L\times2$ and may create a second atom, so this genuinely exceeds the unique-atom subclass.

## 3. Scope

These are explicit consequences of the new cofinal lattice representation theorem and published end-extension results, not independent proofs of those cited theorems. The arbitrary uncountable-base case of Q2, general classification in Q3, and general transfer equivalence in Q4 remain unresolved here. The positive class is not asserted to contain every end-realizable finite lattice. The general background already establishes the easy implications (3) implies (2) by applying (3) to the standard model, and (2) implies (1) since the elementary standard submodel of a model of true arithmetic is an initial segment. No reverse implication for general lattices is claimed.
