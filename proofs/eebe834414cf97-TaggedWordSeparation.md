# Block synchronization versus global subtree tests and numerical tree logics

**Source.** A. Ramanujan, *Blackboards on Trees*, [arXiv:2612.32231v1, Problem 6.3(a,b)](https://arxiv.org/html/2612.32231v1#S6). We resolve the two explicitly named tree-automata target comparisons, and additionally distinguish the existential global-cardinality fragment of MSO from unrestricted cardinality logic. We do not claim the whole of Problem 6.3(c), nor an answer for unrestricted MSO with arbitrary cardinality atoms under quantifiers. Candidate paper proof; independent external review pending.

## 1. A single family of witnesses for every block size

Fix \(k\ge2\). Work on the finite ranked alphabet with nullary symbols \(b_1,\ldots,b_k\), unary symbols \(g_{i,a}\) for \(i=1,\dots,k\) and \(a\in\{0,1\}\), a \(k\)-ary \(f\), and distinct unary \(r_1,\dots,r_{k-1}\).

For a word \(w=a_1\cdots a_m\), define \(c_i(w)=g_{i,a_m}(\cdots g_{i,a_1}(b_i)\cdots)\). Let \(C\) denote the regular domain of trees
\[
 T(w_1,\ldots,w_k)=r_1(\cdots r_{k-1}(f(c_1(w_1),\ldots,c_k(w_k)))\cdots).
\]
Consider \(W_k=\{T(w,\ldots,w):w\in\{0,1\}^*\}\).

**Lemma.** \(W_k\in\mathcal L_{=k}\cap\mathcal L_{\ge k}\); in fact the same automaton accepts it in both modes, even with strict switching.

**Proof.** Use chain states \(s_{i,0},s_{i,1}\), wrapper states \(v_j\) for \(0\le j<k\), and final state \(v_0\). One base component contains all \(b_i\to s_{i,0}\). Four distinct components indexed by \((p,a)\in\{0,1\}^2\) contain precisely the rules
\[
 g_{i,a}(s_{i,1-p})\to s_{i,p}\quad(1\le i\le k).
\]
A separate final component contains every \(f(s_{1,p_1},\dots,s_{k,p_k})\to v_{k-1}\) and all \(r_j(v_j)\to v_{j-1}\). No other rules exist. Hence a complete accepting run is possible only on \(C\). On a branch, consecutive chain positions must be processed by different components: the base component is distinct and then the parity coordinate alternates.

Since an intervening node on a branch is processed between any two nonconsecutive nodes of that branch, no block can process two branch nodes. The final component acts precisely on the spine of \(k\) nodes. As only \(k-1\) nodes follow \(f\), a block of length at least \(k\) containing \(f\) must be the last block, and it consists of this entire spine. Every other block has at most one node per branch and length at least \(k\), so it processes exactly one node per branch. Thus the successive blocks are exactly the horizontal levels; the component's bit coordinate requires all branches' letters to coincide at every nonbase level. Conversely, equal words have just such a level-by-level schedule, each block of length exactly \(k\). This proves the lemma. \(\square\)

A classical bottom-up finite tree automaton cannot recognize \(W_k\): choose an accepted tree with a longer unary branch than its number of states and remove an intervening stretch between repeated states, leaving other branches unchanged. The resulting accepted tree does not have equal words.

## 2. No translation to TAGED on the same ranked alphabet

The global equality/disequality formalism of [Filiot–Talbot–Tison, DLT 2008 and extended 2010 paper, Definition 1](https://verif.ulb.ac.be/filiot/ijfcs-taged.pdf#page=5) attaches two state relations to an ordinary tree automaton and tests them against literal equality or inequality of the subtrees at the corresponding positions. The following argument covers their conjunction-of-relations semantics (including the more general arbitrary relations of the extended paper), not automata with an arbitrary relabeling before equality testing.

Every tree in \(C\) has all of its rooted subtrees pairwise distinct: branch tags separate different branches, height separates positions on one branch, and spine root letters are all distinct and different from branch letters. Consequently, on this regular domain, the truth of a global equality relation for a run depends only on whether each state occurs zero times, once, or at least twice. For distinct states \(q,q'\), an equality requirement between them forbids their simultaneous occurrence. A reflexive equality requirement forbids two different positions bearing that state. All disequalities at distinct positions hold and, if self-pairs are tested and reflexive disequality is allowed, states with such a constraint are simply disallowed. These are precisely finite conditions on the truncated occurrence vector.

A finite bottom-up tree automaton can guess an underlying run and compute this vector, with coordinatewise saturating addition and one contribution from the current node; at the root it tests the constraints and the original final state. Intersection with \(C\) gives an ordinary regular tree language. Thus for every TAGED \(A\), \(L(A)\cap C\) is regular. Were \(W_k=L(A)\), it would be regular, a contradiction. This rules out even a non-effective expressive translation, hence in particular the effective translation in Problem 6.3(a), and answers its separation direction (b).

This uses the usual ranked interpretation of the cited TAGED definition, allowing unary and finite arity symbols, as in Ramanujan's comparison. The same reduction applies to the common binary encoding of constrained automata: if a fixed finite collection of auxiliary constant subtrees occurs repeatedly, one records capped state counts separately for each such equality class and for the other, pairwise distinct subtrees.

## 3. No translation to local Presburger tree automata

[Seidl–Schwentick–Muscholl–Habermehl, *Counting in Trees for Free*, ICALP 2004, §5](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/SSMH-icalp04.pdf#page=6) permits transition preconditions based on a regular expression over the immediate child-state word and Presburger formulas on its state multiplicities.

On any fixed finite ranked alphabet, every symbol \(a\) has fixed arity \(r(a)\). For each state \(q\), the finitely many words in \(Q^{r(a)}\) can be independently tested against the precondition of \(a,q\). Introduce precisely the ordinary bottom-up rules \(a(q_1,\ldots,q_r)\to q\) that pass the test. Bottom-up runs are now exactly the same. Hence on ranked inputs these PTAs recognize only regular tree languages, excluding \(W_k\).

Both separations hold for \(\mathcal L_{\ge k}\) too, by the lemma.

## 4. Additional precise separation for existential global-cardinality MSO

Klaedtke–Rueß [2002 report abstract](https://tr.informatik.uni-freiburg.de/2002/Report177/index.html) and [ICALP 2003](https://doi.org/10.1007/3-540-45061-0_54) study both unrestricted cardinality extensions and decidable fragments. The following claim makes the finite-tree syntax completely explicit, so that it does not depend on identifying them with each other.

Let a language of finite ranked trees be specified by
\[
 \exists X_1\cdots\exists X_d\,[\varphi(X_1,\dots,X_d)\ \land\ P(|X_1|,\dots,|X_d|)],
\]
where \(\varphi\) is plain MSO over the tree and label signature with the displayed free monadic sets, and \(P\) is any predicate on the \(d\)-tuple of natural numbers (Presburger is sufficient). Finite disjunctions are allowed. Then \(W_k\) is not expressible in this fragment.

Indeed, the MSO part is recognized by a finite tree automaton on the alphabet annotated with membership bits for the \(d\) sets (standard MSO/tree-automata equivalence). If it recognized \(W_k\) subject to the global condition, then for every word of length \(m\) choose one accepting annotated run on its diagonal tree. The first branch's signature consists of its automaton root state and the \(d\) local cardinalities of the chosen sets on the branch. There are at most \(|Q|(m+2)^d\) signatures, polynomial in \(m\). For sufficiently large \(m\) two distinct binary words \(u,v\) yield the same signature. Replace the first annotated branch and its run in the diagonal \(v\)-tree with the corresponding annotated branch from the diagonal \(u\)-tree. The root state attachment is unchanged, and every global cardinality is unchanged, so both acceptance conditions survive. Its underlying tree is \(T(u,v,\dots,v)\notin W_k\), a contradiction. For finite disjunctions record also the chosen disjunct, multiply by a fixed constant and use the same argument. \(\square\)

The argument in fact works for a finite tree automaton with arbitrary global predicates of a fixed finite list of run counts. It does **not** prove a separation from full MSO with arbitrary positions of cardinality tests: for example, that stronger logic expresses \(W_k\) by comparing the sizes of predecessor sets of branch positions within universal/existential position quantification, matching letters at equal depths. Thus the unrestricted syntax needs a different witness or translation. We leave that comparison open.

## Scope and source audit

The synchronizing block idea is credited to Ramanujan's Theorem 5.3; we add letter-sensitive components and a distinct final component. The two specified automata-formalism targets in Problem 6.3(a,b) have complete negative translation and positive separation answers. The arbitrary-cardinality MSO comparison and general converse (c) are not claimed. The explicit existential fragment is a further precise result, not a solution of full MSO. Bounded searches using the paper ID/title and the formalism names plus solution/translation terms found the question/mirrors and background sources, no matching public answer as of 27 Dec 2026 UTC. The ICALP 2003 article's complete text was not available in the search result; hence its unrestricted and restricted syntax are not conflated. No global priority assertion is made.
