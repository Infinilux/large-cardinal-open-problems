# Adaptive property testing of regular languages: the exact linear-or-trivial dichotomy

**Candidate paper result, 31 December 2026.** This answers the adaptive-query classification question of Bathie–Fijalkow–Mascle, [The Trichotomy of Regular Property Testing, ICALP 2025, arXiv v2, §§1.2 and 7](https://arxiv.org/html/2504.19152v2#S7). The same proof gives a complete adaptive classification for ordinary edit distance, not merely for the Hamming distance of their trichotomy.

## 1. Statements

Fix a regular language \(L\) over a finite alphabet and a finite automaton recognizing it. As in source Definitions 6–7, the input length \(n\geq1\) is known, a query reads an individual letter, an \(\varepsilon\)-far input satisfies \(d(w,L)\geq\varepsilon n\), and the query bound is a worst-case bound over both the input and the randomness. We allow adaptive queries but retain perfect completeness and rejection probability at least \(2/3\) for far inputs. Ordinary edit distance permits substitutions, insertions and deletions, each of unit cost, and permits the target word to have any length; Hamming distance is infinite between unequal-length words.

**Theorem 1 (Hamming dichotomy).** Every regular language has an adaptive, perfectly complete \(\varepsilon\)-tester using \(O_L(1/\varepsilon)\) queries. The optimal adaptive complexity is either trivial in the sense of source Definition 3 (zero queries for all sufficiently large lengths for each fixed \(\varepsilon\)), or \(\Theta_L(1/\varepsilon)\). The trivial languages are exactly the source's Hamming-trivial languages, characterized by the absence of blocking sequences at every recurrent accepting length residue. The nonadaptive hard class disappears under adaptivity.

**Theorem 2 (Edit dichotomy).** Every regular language has the same adaptive \(O_L(1/\varepsilon)\) upper bound for ordinary edit distance. Its edit-trivial languages are precisely the finite languages and the languages admitting a trim recurrent strongly connected component (SCC) whose ordinary internal factor language is the whole \(\Sigma^*\). Every other regular language requires \(\Omega_L(1/\varepsilon)\) adaptive queries. The latter lower bound and the lower bound of Theorem 1 hold even for bounded two-sided error.

All constants may depend on the fixed automaton, as permitted in the original question. The main new ingredient is a way to sample minimal forbidden factors with bounded expected query cost independent of their lengths. It works in arbitrary finite automata, not just automata with special visible delimiters such as the source's Proposition 36.

## 2. Suffix-image stopping rule

Consider a recurrent portal \(P=s,x\leadsto t,y\) of an accepting SCC-path in the source notation. Let \(p\) be the common modulus used there, and \(C\) the portal's SCC. We fix the input word \(w\) of length \(n\), with positions numbered from zero, so every factor retains its absolute position modulo \(p\).

For a position \(i\), let \(S_i\subseteq C\) consist of the states reachable internally from \(s\) on a walk of length \(i-x\pmod p\). Let \(T_j\subseteq C\) consist of the states from which \(t\) can be reached internally on a walk of length \(y-j\pmod p\). These are computable from the portal alone, periodic in their indices. As in the source's Lemma 82, the positional factor on the interval \([i,b]\) is permitted by the portal exactly when
\[
D_{i,b}\cap T_{b+1}\ne\varnothing,
\qquad D_{i,b}:=\delta_C(S_i,w[i..b]).
\tag{1}
\]
Here \(\delta_C(X,v)\) denotes the set of all destinations of internal runs with initial states in \(X\) and word \(v\). It is a deterministic transformation of state *sets*, even if the automaton is nondeterministic. To verify (1), concatenate a walk from the entry, the factor's internal run, and a walk to the exit, each with the required residue. Conversely a permitted factor occurs in such an internal word. The use of different initial sets for different suffix starts is important.

A single sampling round chooses a uniform position \(i\in\{0,\ldots,n-1\}\). Read consecutive positions beginning at \(i\). After reading position \(b\), compute the sets \(D_{j,b}\) for every \(j\in[i,b]\) from the already-read letters, starting each suffix with its own \(S_j\). The round proceeds as follows:

1. If \(D_{i,b}\cap T_{b+1}=\varnothing\), return the interval \([i,b]\) as a blocking factor.
2. Otherwise, if \(D_{i,b}=D_{j,b}\) for any \(j>i\), stop without returning a factor.
3. Otherwise continue, or stop at the end of the input.

The computation of reachable sets uses no additional input queries. A round may read a long interval; the crucial point is its average length.

**Lemma 3 (Coverage).** A round starting at the beginning of any occurrence of a minimal blocking factor for \(P\) returns that factor.

Indeed, if \([i,b_*]\) is minimal, (1) rules out the first stopping rule at every proper prefix. If the second rule held at some \(b<b_*\), then for the same later input letters the set-image equality would persist up to \(b_*\). Using the same terminal set \(T_{b_*+1}\), the proper suffix \([j,b_*]\) would be blocking as well, contrary to minimality. Hence the round reaches the first rule precisely at \(b_*\). \(\square\)

**Lemma 4 (Expected cost).** For any fixed input, the expected number of letters read in one round is at most \(1+2^{|C|}\).

For the proof consider hypothetically one round starting at every position, always on this same fixed input. Call a start live after position \(b\) if its round has read through that position and will continue. The reachable sets \(D_{i,b}\) for all live starts at \(b\) are pairwise distinct: if two starts \(i<j\) were live and their images equal, the round at \(i\) would have stopped by rule 2, since its suffix calculation includes the start \(j\). This is an equality of actual subsets of the finite state set, not a claim about probabilities or independent phases.

There are at most \(2^{|C|}\) live starts at any position. Each hypothetical round reads its first letter, and every later read of position \(b+1\) arises from a live start after \(b\). Summing over all \(n\) starting positions, the total number of reads is at most \(n+(n-1)2^{|C|}\). Dividing by \(n\) proves the bound. \(\square\)

In particular, the sampling cost estimate holds on every input, even a positive word and even the hard distributions constructed in the nonadaptive lower bound. The adaptive stopping rule does not need a promise about blocking-factor length or density.

## 3. From a portal to an arbitrary accepting SCC-path

We use exactly the combinatorial decomposition and separation result of the source (Lemma 54), without assuming that a whole word belongs to a single recurrent SCC.

Let \(K\) be the maximum number of portals of an accepting SCC-path, \(n_0\) the cutoff beyond which only the infinite-language paths matter, and \(C_0,R\) the constants of Lemma 54, with \(R\ge K\). If \(n<\max(n_0,2C_0/\varepsilon)\), read the input in full and decide membership. If the length is infeasible for the language, reject with zero queries. Otherwise, for \(r=n\bmod p\), consider the finite nonempty family \(\Pi_r\) of accepting infinite-language SCC-paths of this residue.

Let \(M\) be the number of pairs \((\pi,h)\), with \(\pi\in\Pi_r\) and \(P_h\) a recurrent portal of \(\pi\). For each such pair independently, perform
\[
t=\left\lceil \frac{C_0}{\varepsilon}\log(6M)\right\rceil
\tag{2}
\]
uniform-start rounds of §2 for its portal, retaining every blocking interval returned. For each returned interval query up to \(K\) additional letters on either side (clipped at the ends). This is merely extra evidence, at cost at most \(2K\) per round.

Reject only if the queried positions exhibit an occurrence of a strongly blocking sequence for every \(\pi\in\Pi_r\): one disjoint ordered factor for each portal, including the transient portals, each factor blocking its designated portal. Such an occurrence can be determined by exhaustive computation without additional queries. By the source's Lemmas 45 and 49, a word in the language cannot meet this rejection condition. In particular the algorithm is perfectly complete.

If \(w\) is \(\varepsilon\)-far in Hamming distance, Lemma 54 gives for each pair \((\pi,h)\) exactly \(N=\lceil\varepsilon n/C_0\rceil\) designated blocking factor occurrences. All these occurrences across the pairs are separated by at least \(R\) unused positions, avoid the initial and final \(R\) positions, and for a fixed \(\pi\) the occurrences assigned to its recurrent portals are ordered in their portal order. Shrink each designated occurrence to an arbitrary minimal blocking factor inside it. They retain the separation and order and have distinct starts within each pair.

By Lemma 3, the probability that a given round for \((\pi,h)\) finds a designated minimal blocking occurrence is at least \(N/n\geq\varepsilon/C_0\). The probability of missing the designated occurrences in all \(t\) rounds is at most \(\exp(-tN/n)\le1/(6M)\). By a union bound, with probability at least \(5/6\) every pair has a designated hit.

On this event choose one designated hit for each recurrent portal of a given \(\pi\). They are disjoint, ordered and separated by at least \(K\) positions. Assign to the transient portals between successive recurrent portals distinct queried single letters immediately following the previous hit; before the first recurrent portal use letters preceding its hit. The initial/final buffers and separation ensure these positions exist, have been queried, and are distinct from the chosen hits. Every nonempty factor is blocking for a transient portal. Hence these factors give the required strongly blocking sequence, exactly as in the proof of the source's Theorem 52. This works simultaneously for all \(\pi\).

The algorithm described so far has a fixed number of rounds, and by Lemma 4 its expected total query cost is at most
\[
B=M t(1+2^{|Q|}+2K)=O_L(1/\varepsilon)
\tag{3}
\]
for *every* input word. Impose a deterministic query budget \(\lceil6B\rceil\); if the next query would exceed it, terminate and accept (or reject immediately if the certificates already suffice). For each fixed input, Markov's inequality gives probability at most \(1/6\) that the untruncated algorithm would exceed the budget. Combining with the designated-hit event proves rejection probability at least \(2/3\) on far words. Accepting on truncation preserves perfect completeness. This establishes the asserted worst-case adaptive upper bound, not merely an expected bound.

## 4. Optimality and the Hamming-trivial class

Hamming-trivial languages have zero-query large-length testers by the original characterization (source Lemmas 70–74 and Definition 3). For completeness, we explain the matching lower bound against even two-sided adaptive testers in a way directly compatible with the positional setting.

If \(L\) is nontrivial, source Lemma 74 produces, at some recurrent accepting residue, arbitrarily large lengths \(n\) with \(L\cap\Sigma^n\ne\varnothing\) and a word \(w\) containing \(a n\) pairwise disjoint occurrences of a fixed sequence strongly blocking for every accepting path of that residue, for some constant \(a>0\). Here an occurrence consists of disjoint factor positions; distinct occurrences have disjoint supports. This is the repeated padded blocking sequence construction in that lemma.

Fix an accepted word \(u\) of that length. Partition the sequence occurrences into groups of \(m=\lceil\varepsilon n\rceil\) occurrences, ignoring any remainder. For each group \(j\) let \(v_j\) be the word obtained by overwriting the group's support in \(u\) with the letters of \(w\) on those positions. Each \(v_j\) contains all \(m\) of that group's disjoint strongly blocking sequences, so fewer than \(m\) substitutions leave at least one intact, and therefore cannot make it accepted (source Lemma 49). Thus every \(v_j\) is \(\varepsilon\)-far. The modified supports for different groups are disjoint, and for sufficiently large \(n\) and sufficiently small \(\varepsilon\) there are \(\Omega_L(1/\varepsilon)\) groups.

Couple a randomized adaptive tester on \(u\) and \(v_j\) with the same random choices. Until it first queries the group's support the transcripts are identical; this is true for adaptive algorithms because they choose their next position using only past answers and the same random choices. Its rejection probability must differ by at least \(2/3\) with perfect completeness, or at least \(1/3\) with error at most \(1/3\) on both sides. Therefore for each group the probability of hitting its support on the execution on \(u\) is at least \(1/3\). A run using at most \(q\) queries hits at most \(q\) disjoint group supports, yielding \(q\geq\Omega_L(1/\varepsilon)\) by summing the hit probabilities. This also recovers the adaptive lower bound of [Alon et al. 2000, Proposition 2](https://www.cs.princeton.edu/courses/archive/spr04/cos598B/bib/AlonKNZ-regular.pdf) in the source setting. The trivial and nontrivial classes exhaust the possibilities by the source's characterization.

## 5. Ordinary edit distance: exact triviality and the remaining lower bound

The upper bound remains valid under ordinary edit distance, since every Hamming substitution sequence is an admissible edit sequence, including the case of infinite Hamming distance. The same tester may reject immediately at infeasible lengths without violating perfect completeness.

For edit-triviality, a finite language is zero-query testable beyond its maximal accepted length (reject). Now let the automaton be trim and the language infinite. Suppose some recurrent SCC has every ordinary word as the label of an internal path, with arbitrary start and end states. Given any word \(w\), choose such an internal path for \(w\), prepend a path from the initial state to its start, and append a path from its end to an accepting state. Trimming gives both paths with lengths at most \(|Q|-1\). Thus \(d_{\rm edit}(w,L)\leq2|Q|\) for every \(w\) and the always-accept rule works whenever \(\varepsilon n>2|Q|\).

Conversely suppose every trim recurrent SCC has an ordinary blocked word. Each transient SCC has no nonempty internal word, so it too has an ordinary blocked word since an infinite language requires a nonempty alphabet. Concatenate one such nonempty word per SCC into a fixed word \(W\) of length \(\ell\). It is blocked in every SCC, because any internal reading of \(W\) would read its designated blocked factor.

Consider an arbitrary word containing \(m\) disjoint occurrences of \(W\). In an edit alignment to an accepted word, call an occurrence preserved when none of its input letters is deleted or substituted, and no output insertion occurs between any two consecutive letters of the occurrence. Every edit can spoil at most one of the disjoint occurrences (an insertion between occurrences need not spoil either). The preserved occurrences are disjoint contiguous factors of the output word. In an accepting run each such occurrence must use at least one inter-SCC transition, since no SCC admits \(W\) internally. Along any run there are at most \(K-1\) inter-SCC transitions, where \(K\) can be taken to be the number of SCCs. Distinct preserved occurrences consume distinct transitions. It follows that
\[
d_{\rm edit}(w,L)\geq m-(K-1).
\tag{4}
\]
This is a statement about arbitrary insertions/deletions and arbitrary target length, not a fixed-position Hamming argument.

Take arbitrarily large accepted lengths \(n\), and fix an accepted word \(u\) of length \(n\). Split the first \(\ell\lfloor n/\ell\rfloor\) positions into blocks of length \(\ell\), and partition these blocks into disjoint groups of \(m=\lceil\varepsilon n\rceil+K\) blocks, discarding any remainder. For each group overwrite its blocks in \(u\) by copies of \(W\), giving a new word \(v_j\) of the same length. By (4), each \(v_j\) is edit-\(\varepsilon\)-far. Their modification supports are disjoint, and for sufficiently small \(\varepsilon\) and large accepted \(n\) the number of groups is \(\Omega_L(1/\varepsilon)\). The same adaptive transcript coupling of §4 proves the asserted lower bound, even with two-sided error. In particular no zero-query large-length tester is possible in this case. This completes both dichotomies.

## 6. Effective classification

The edit condition in Theorem 2 is residue-free. It can be checked for a given finite automaton: test finiteness, and for each trim SCC test universality of the ordinary factor automaton with all of that SCC's states initial and accepting. This yields a PSPACE upper bound for NFA input by subset reachability.

For a recurrent SCC of period \(d\), ordinary factor universality is equivalent to permitting all positional factors in the source's sense. Indeed, if some word \(z\) cannot be read from a certain cyclic class, form a word containing a copy of \(z\) starting at each of the \(d\) relative residues modulo \(d\) (insert arbitrary padding as needed between the copies). Any initial class of an internal reading would put one copy in the forbidden class, contradiction. The converse is immediate. On strongly connected infinite NFAs the ordinary criterion therefore coincides with the source's Hamming-triviality criterion; for finite ones both notions are trivial. The source's PSPACE-hardness of triviality already for strongly connected NFAs (Theorem 78) gives PSPACE-completeness of adaptive edit-triviality, and by complement also of its nontrivial class.

For a DFA (treated as partial after trimming), an SCC permits every ordinary word iff every state has an internal transition on every letter. Sufficiency is immediate. If an internal transition is missing at a state \(q\), start with the set of all possible initial states and repeatedly take a surviving current state to \(q\) along an internal path, then read the missing letter. At least that surviving state-image disappears, no disappeared image can reappear, and determinism prevents branching into new images that would increase their count. After finitely many rounds a word has no internal reading from any state. Hence adaptive edit-triviality and its complement are polynomial-time decidable for DFA input by a trim/SCC scan and finiteness check. This contrasts with Hamming-triviality, where length residues matter.

For adaptive Hamming testing the source's triviality criterion remains in force; the two nonadaptive nontrivial classes merge. Thus its exact NFA classification complexity is the source's PSPACE-complete triviality versus nontriviality. The companion DFA-input result gives coNP-complete triviality and NP-complete nontriviality.

## 7. Scope and priority

The original v2 expressly asks for adaptive query classification after Proposition 36 demonstrates the failure of its nonadaptive characterization. Our proof credits and uses the source's portal representation, Lemmas 49, 54, 74 and the existing regular-language triviality result, but replaces the multiscale sampler by the suffix-image stopping rule. This eliminates the logarithmic factor for every regular language under adaptive queries. The edit-distance criterion is for the ordinary metric of Definition 6 with unrestricted target lengths. We do not claim the original *nonadaptive* edit-distance classification, nor a classification of edit variants requiring the target length to equal the input length. The November 2026 v2 of the source still leaves adaptive classification open; a bounded search of the authors' title, recent adaptive regular-language testers and relevant property-testing literature found no matching linear-query general result. The 2021 weighted-edit paper is credited for the earlier logarithmic nonadaptive upper bound.

**Provisional v1.3 assessment:** K=4.2, A=5.0, I=4.4, D=4.0, T=4.5, effective A=5.0, total 4.42. The amplitude reflects a complete answer to the explicitly open adaptive question, including arbitrary NFAs and worst-case rather than expected query bounds. The increment is the uniform removal of the logarithmic factor from the known nonadaptive bound, beyond the special delimiter example; applications include the exact adaptive edit-distance dichotomy and the NFA/DFA classification consequences; the stopping rule uses only equality of finite continuation-state sets and applies uniformly to positional regular factor languages. Candidate paper proof, not independently peer reviewed.
