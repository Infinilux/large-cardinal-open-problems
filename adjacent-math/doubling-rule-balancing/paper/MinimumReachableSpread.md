# Exact minimum spread under the doubling rule

Source: Schürenberg–Freudenberg, [Fair balancing of numbers under the doubling rule](https://arxiv.org/pdf/2612.34504#page=18), §6 fourth bullet ("Other targets"). We determine the minimum reachable difference of the greatest and smallest counts, also for nonfairable initial distributions.

An initial distribution d has k positive integer counts of sum N. A nonempty-preserving move acts on unequal counts x<y by (x,y)↦(2x,y−x) up to permutation. Put G=gcd(d), normalize e=d/G, write n=N/G=qk+r (0≤r<k), and let s be the number of odd entries of e. For r>0 put t=r when q is even and t=k−r when q is odd.

**Theorem.** For k≥3 the least reachable spread is
\[
 \Delta_{\min}=
 \begin{cases}
 0,&r=0\text{ and }q\text{ is a power of two},\\
 G,&r>0\text{ and }s\ge t,\\
 2G,&\text{otherwise.}
 \end{cases}                                                     \tag{1}
\]
For k=1 it is zero. For k=2 put n=2^a m with m odd. If m=1 the minimum is zero. Otherwise, writing r_j=(2^j e_1\bmod n) in {1,…,n−1}, the minimum is
\[
 G\min_{0\le j<a+\operatorname{ord}_m(2)}|n-2r_j|.
\]
Here ord_m is the multiplicative order modulo m. This last formula is an explicit finite arithmetic orbit, not an enumeration of the state graph for k≥3.

Scaling by G commutes with legal moves. All reachable counts remain multiples of G, so it suffices to prove the formula when G=1. The source's Theorems 1 and 2 give the two fairability cases in (1): for integral average q, its odd part must equal one; for nonintegral average, the normalized gcd is one and the needed number t of odd fields cannot exceed s. If r=0 a spread of one is impossible unless the counts are already equal, by the integral average; for r>0 the fair target is the only spread-one distribution. Thus in the other cases the minimum is at least two. We now prove a positive-count reachable target of spread two exists.

## Lemma A: mixed parity accessibility with at least two odd fields

Within the set of positive distributions of fixed sum and length, gcd one and fixed odd count s≥2 with at least one even field, all unordered distributions are mutually reachable using odd–even interactions only. In an odd-even pair its total is odd; doubling modulo that total is a finite permutation (the source's Lemma 4.4), so the inverse of each such interaction can be realized by finitely many forward interactions of that same pair. These moves preserve the number of odd fields and the full gcd (the latter stays odd and its odd part is an invariant from the source).

Consider the orbit under such reversible moves, and let m be the least odd entry occurring anywhere in this finite orbit. Choose a state with an odd entry m. Every even entry c in that state is at least 2m: if c<m, the interaction leaves the odd entry m−c<m, and if m<c<2m it leaves the odd c−m<m. Equality to m is impossible by parity. Interact m with an even c≥2m to create an even measuring cup of size 2m.

Keeping this cup, one can transfer 2m from any odd field A>2m to any other odd field B: A pays 2m to the cup, giving size 4m. An inverse step in the odd-even pair (B,4m) returns the cup to 2m and changes B to B+2m (it is the inverse of the allowed forward step from (B+2m,2m)). Thus repeated transfers reduce an odd field to its odd residue z∈[1,2m−1] modulo 2m. In any state with this cup all odd counts must be divisible by m: a residue z<m contradicts the minimality of m, whereas z>m would interact with the cup to leave a positive odd 2m−z<m. Hence the residue is m. For every other even count F, use inverse odd-even moves with an odd field while keeping the cup fixed to successively halve F until its odd part appears as an odd entry. More explicitly the unique even count 2b and odd count A have a positive predecessor (b,A+b); if b is even, this halves the even entry, and if b is odd, it supplies the desired odd entry. Therefore the original F is also divisible by m. All counts in the cup state are multiples of m, so gcd one forces m=1.

We have reached a cup of size 2. Transfer surplus even amounts from s−1 odd fields to a single odd reservoir, leaving each of those fields at 1. For any other even field F>2, interact it with a non-reservoir odd field of size 1, turning the pair into an even 2 and an odd F−1. Use cup transfers to reduce the latter back to 1 and put its surplus into the reservoir. This leaves every even field equal to 2, s−1 odd fields equal to 1, and a unique remaining odd reservoir determined by the sum. The canonical distribution is therefore the same for all initial states with these parameters. All interactions were reversible on unordered states, establishing mutual accessibility.

## Lemma B: one odd field and neighboring even targets

Suppose the total is odd, there is exactly one odd initial entry, and gcd is one. Consider a positive target consisting of an odd o and k−1 even counts, where each even count is one of o−1 or o+1, and all even target counts are at least two. This target is reachable. Modify the source's Algorithm 2 to retire the even target counts in nondecreasing order.

With k'≥3 active fields, use Lemma 4.6 of the source to get an active piggy bank P of size one. Let L be the smallest desired active even target; every other desired even count is at least L and o≥L−1, so the active sum is at least k'L−1. The two largest other fields U,V can be made both at least L by the source's Step 2: if U<L, their total is at least (k'L−1)−1−(k'−3)(L−1)≥3L−2. Keep letting larger V pay smaller U until U≥L; then U≤2L−2 and V≥L, without emptying either. Rename so U≤V. Cut U down to L using binary absorption Lemma 4.3 with piggy bank P=1, donor U and reserve V; its strict inequalities hold since U>L and V≥U (if U=L no cut is needed). Retire U. P is a power of two, and the active sum remains odd since the retired field is even; hence the active gcd is odd and divides a power of two, so is one again. Repeat until just two active fields remain. Their sum is odd and one is a power of two, so Lemma 4.4(c) reaches their neighboring target values, which are an even count and o. This proves the lemma. If only one of the two possible positive even values occurs the argument is unchanged; the last pair is still neighboring.

## Constructing the spread-two targets

When r>0 but s<t, first note that r and s have the necessary parity relationship and s≥1 by gcd one. In the deficient cases q≥2: if q=1, at least k−r fields of every distribution must be one, giving s≥k−r=t. When q is even take a target of
    s copies of q+1 (odd),
    (r−s)/2 copies of q+2 (even),
    and all remaining copies of q (even).
The multiplicities are nonnegative integers, the two even values both occur because r>s and r<k, the total is n, the odd count is s, and the gcd is one. Here s<k. When q is odd (thus q≥3), take
    s copies of q (odd),
    (r+k−s)/2 copies of q+1 (even),
    and all remaining copies of q−1 (even).
Again the multiplicities are positive for both even values by s<k−r, total n, and gcd one. In both constructions the spread is exactly two. If s≥2, Lemma A applies; if s=1, Lemma B applies since the only odd value lies between the two even values.

Now let r=0 and q not be a power of two (q≥3). If all initial entries are odd, they cannot all equal q since gcd is one and q>1. Make one move between two unequal odd entries, both of which become even, leaving s=k−2≥1. In this normalized case the new gcd remains one (an odd entry remains, and the odd part is invariant). We now have mixed parity.

If q is even, s is even and positive; take s/2 copies of q−1 and s/2 copies of q+1 (both odd), with the remaining entries q (even). This has gcd one, spread two, same total and odd count; s≥2, so Lemma A applies. If q is odd, the number E=k−s of even entries is positive and even. Take s copies of q (odd), E/2 copies of q−1 and E/2 copies of q+1 (even). Again gcd one and spread two. Use Lemma A for s≥2 or Lemma B for s=1.

These give the required targets in every nonfairable case and prove (1). In those cases n≥2k, so allowing a move that empties a field cannot improve the minimum: every state with a zero has a maximum at least ceil(n/(k−1))≥3. The fairable cases already attain spread zero or one, and a strict improvement is impossible by the sum, so the minimum is the same if zero-producing moves are allowed under the original rule.

## Two fields

With normalized gcd one, each nonempty unequal pair corresponds to the single forward update r_j↦2r_j mod n on one labeled coordinate. If n=2^a, the normalized starting count is odd and this orbit reaches n/2 after at most a−1 steps, giving equality. Otherwise m>1 and the count is coprime to n initially, so after a steps the nonzero residue is divisible by 2^a but not m; thereafter it is periodic with period ord_m(2), possibly with the transient part also containing repeated unordered states. It never reaches zero or equal counts. The smallest spread is therefore exactly the arithmetic minimum in the theorem. At n=2 the equality case is immediate.

Status: fully determines the minimum for all k. The proof for k≥3 is constructive and symbolic; a separate finite sanity check over 30,353 unordered gcd-one states with k=3,…,6 and n≤40 agreed with the formula but is not used in its proof. Published fairability and binary-absorption tools are explicitly reused. Actual WRS/IIS/Luminary and related-literature checks found no matching prior solution; external review pending.
