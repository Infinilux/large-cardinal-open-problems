# Exact packing total numbers of long paths and least infinite-family value

**Literature audit:** the exact threshold for paths is reported as computer-known in the source's later revision; the recurrence below independently verifies it, not counted as a new solution. The separate question of the least value occurring for infinitely many connected finite graphs is explicitly open in §5; searches of the WRS source-index returned only the cycle classification and strict-gap articles. Note the connected restriction: literally for arbitrary disconnected graphs the answer is 1 via arbitrarily many isolates.

Source: Jasmina Ferme and Daša Mesarič Štesl, [On packing total coloring](https://arxiv.org/abs/2508.08691), Theorem 5 and open questions in §5. Two answers: every P_n with n>=14 has packing total chromatic number 8, and the least integer k realized by infinitely many pairwise nonisomorphic connected graphs is 8. First we give a proof of the latter independent of computer enumeration.

## Least k with infinitely many connected examples

Packing total coloring of G is packing coloring of its total graph T(G). A subgraph restriction of a packing total coloring remains valid because removing graph vertices/edges never decreases distances between surviving elements. Thus the parameter is monotone under subgraph inclusion.

The total graph T(P_n) is the square of the path on 2n−1 vertices, as seen by alternating original vertices and edges along their linear order. Its distances coincide with the distances on the corresponding interval of the infinite distance graph D(1,2)=Z with moves 1 or 2. It is known by Togni (Discrete Applied Mathematics 167 (2014), 280–289; cited as [14] by the source) that the packing chromatic number of D(1,2) is 8. Hence all finite paths have packing total number <=8, but not all finite paths can be colored with 7: otherwise compactness on the product of seven finite colors over Z would give a packing 7-coloring of the infinite graph. So some P_N is not 7-colorable, and by monotonicity every P_n for n>=N has value exactly 8.

Suppose a connected graph G has packing total number k<=7. Unless it is the one-vertex graph, the source's Proposition 3 gives Δ(G)+2<=k, thus Δ(G)<=5. It also cannot contain P_N even as a noninduced subgraph, so its diameter is at most N−2. The usual breadth-first degree-diameter bound then gives a uniform bound on its order, e.g. 1+5 sum_{j=0}^{N−3} 4^j. Only finitely many isomorphism types are possible. Consequently no k<=7 is realized by infinitely many connected graphs, whereas k=8 is realized by all sufficiently long paths. This proves the sharp minimum without any finite-search premise.

## Exact finite threshold N=14

Here we use a finite reachability proof with explicit reproducible recurrence. In the square of the integer path, two positions distance d apart have graph distance ceil(d/2). To place the same color i twice requires d>=2i+1. Track a seven-tuple of cooldowns c_i between 0 and 2i after each prefix. Initially all zero. A color i may be appended iff c_i=0; then update its cooldown to 2i and decrement all others toward zero. Inductively this encodes exactly the permissible gaps, so reachable states after l steps correspond exactly to all lawful length-l words, modulo forgetting irrelevant past information.

Starting at zero, the exact cardinalities of the reachable state frontiers at lengths 0,...,27 are

    1,7,42,210,870,2640,6260,10536,14424,15576,
    14352,11324,8390,5922,4120,2562,1387,862,523,
    325,185,88,44,28,19,10,2,0.

The following self-contained integer recurrence reproduces the certificate (no heuristic pruning or floating-point comparisons):

```python
F = {(0,)*7}
counts = [len(F)]
for length in range(1, 28):
    G = set()
    for c in F:
        for i in range(7):
            if c[i] == 0:
                d = [max(a-1,0) for a in c]
                d[i] = 2*(i+1)
                G.add(tuple(d))
    F = G
    counts.append(len(F))
assert counts == [
    1,7,42,210,870,2640,6260,10536,14424,15576,
    14352,11324,8390,5922,4120,2562,1387,862,523,
    325,185,88,44,28,19,10,2,0]
```

The empty frontier is a finite exhaustive proof of no length-27 word. As a check on tightness, a valid length-26 word is

    2,1,3,4,1,2,6,5,1,3,2,1,4,7,1,2,3,1,5,6,2,1,4,3,1,2.

Therefore T(P14), whose interval has 27 vertices, requires at least eight colors. Together with the known infinite 8-coloring and monotonicity, this gives exact value 8 for all n>=14. Combined with the source's values for n<=13 it determines every finite path. Restricting cyclic colorings to a spanning path also gives the lower bound 8 for cycles of order >=14 (not an exact classification of those cycles). Independent execution of the recurrence reproduced all counts; Lean certificate and external review pending.
