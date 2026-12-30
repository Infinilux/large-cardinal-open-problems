# Ascent sequences simultaneously avoiding 0120 and 0121

We give an exact ordinary generating function, a compressed counting recurrence, and the logarithmic asymptotics for the simultaneous avoidance class left open in [*Simultaneous avoidance of length-4 patterns in ascent sequences*](https://dmtcs.episciences.org/en/articles/17977). This note does not enumerate either single-pattern class. No Lean is used.

Let a_n count the sequences, including a_0=1. An ascent sequence starts with 0, and a new entry is at most one plus the number of ascents in the existing prefix. Pattern occurrences are subsequences, with equalities as well as inequalities preserved.

## The compressed generating tree

Before the first entry y≥2 the word is binary. If the binary prefix has length m and r ascents, then 2≤y≤r+1; this step is an ascent. From that point on 0 and 1 are forbidden: 0,1,y already occurred, so appending either 0 or 1 creates a prohibited pattern. Afterwards an already seen positive value b is forbidden exactly when some later entry was larger than b; the initial 0 supplies the smaller entry in a 0121 occurrence. A value never seen before cannot complete either prohibited pattern.

List the currently usable values in increasing order, omitting forbidden values, and mark an unseen value by 0 and a seen one by 1. The last entry is the first 1: appending a value permanently forbids every smaller seen value. The cap on allowed values is recorded by the end of the list. The transition for a chosen position is:

1. Left of the first 1: change the selected 0 to 1, with no ascent.
2. At the first 1: leave the label unchanged.
3. Right of the first 1: erase all 1s to its left, keep the zeros, mark the chosen position 1, and append a 0 for the one new value allowed by the ascent.

Each legal extension chooses exactly one position; repeated transition destinations are counted with multiplicity. The label ends with a 0 and never grows: every growing-cap step deletes at least one 1, and the other steps do not change the length.

There are binom(m,2r) binary prefixes of length m with r ascents, since they have either 2r-1 or 2r changes of bit (choose their positions and apply Pascal's identity). After y the initial label is 0^(y-2) 1 0^(r+2-y), of length r+1. Let T_r be the finite matrix of transition counts on binary labels of length at most r+1 ending in 0 with at least one 1. Let b_r mark the r initial labels of length r+1 with exactly one 1. Then, writing 1 for the column of ones,

    A(z) = 1 + z/(1-2z) + sum_{r>=1} (z/(1-z))^(2r+1) b_r^T (I-zT_r)^(-1) 1.

The factor comes from summing binom(m,2r) z^(m+1) over m, and the first two terms count the binary-only words including the empty word. The sums are formal and finite in each degree. The first values are
1, 1, 2, 5, 13, 34, 90, 244, 683, 1980, 5945, 18470, 59306.

## Logarithmic growth

We prove log a_n = n log n - 2n log log n + O(n), with natural logarithms.

**Lower bound.** For large n take r=floor(n/log n) and B=floor(log n). The prefix (01)^r followed by r+1 gives the label 0^(r-1)10. The following block returns to this label. Descend to its first zero. Then make B successive ascents to original zeros strictly between the new first 1 and the original higher 1, in increasing order. At each step only the lower 1 is erased. Next ascend to the original higher 1 and then to the last zero. This uses B+3 steps and admits binom(r-2,B) different sequences of choices. Repeat floor((n-2r-1)/(B+3)) times and pad by repeating the last entry. The middle steps occupy n-O(n/log n) positions, and binom(r-2,B)>=[(r-2)/B]^B. Taking logarithms proves the lower estimate.

**Upper bound.** Fix r and count descents D, ascents to an unseen value B, and ascents to a seen value E, after the first high entry. The binary prefix, first high entry, and step types together have at most exp(O(n)) choices. For each ascent record the number t of erased ones. Since each ascent changes label length by 1-t and the initial length is r+1, sum(t-1)<=r, so these integer codes cost exp(O(n)) choices. On a descent there are at most r+1 choices. A seen ascent is determined by t. For an unseen ascent also record the number of zeros skipped between the former first 1 and the chosen position; this determines the choice given t. The count of leading zeros increases by that skipped-zero count on an ascent, and each descent decreases it by at most r+1. Hence the total skipped is at most (r+1)(D+1). Thus the extra multiplicative factor is at most
(r+1)^D binom((r+1)(D+1)+B,B).

The final number of ones equals 1+D-E-sum(t-1) and is at most r+1, so D<=E+2r. The first high entry costs at least 2r+1 letters. Consequently M=n-B-D is at least max(2r,D). If B<n/3, then B+D<2n/3 and a crude n choices per ascent-to-unseen or descent suffices for the claimed upper bound. Otherwise let L=log n, u=(r+1)L/n and v=(D+1)L/n. The standard bound binom(K,B)<=(eK/B)^B gives log of the extra factor at most
(B+D)(L-2log L)+D log L+n(log^+u+log^+v)+O(n).
Since M>=max(2r,D), for sufficiently large n the deficit M(L-2log L) absorbs D log L and leaves at least c(r+D)L for an absolute c>0. The remaining positive logarithms are absorbed up to O(n) by log^+s<=cs+O(1). Summing over polynomially many choices of the counts preserves O(n). Binary-only words are exponentially fewer.

As a consequence a_n is not P-recursive. Indeed b_n=a_n/n! satisfies -log b_n=2n log log n+O(n); its generating function is entire of infinite order, by the Cauchy coefficient bound. An entire D-finite function has finite order: outside a circle containing the roots of the leading polynomial, its companion first-order system has coefficients bounded polynomially in |z|, so integration along rays bounds the function by exp(O(|z|^C)) for some constant C. If a_n were P-recursive, dividing by n! would preserve P-recursiveness, making this entire generating function D-finite, a contradiction.

