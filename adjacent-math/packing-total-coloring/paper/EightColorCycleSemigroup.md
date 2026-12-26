# Exactly which long cycles admit an eight-color packing total coloring

**Literature audit pending:** the WRS archive [20 December 2026, WRS-P010929](https://worldresearchstate.com/research/browse/2026-12/22/) lists an earlier report titled *A numerical semigroup for packing total colourings of cycles*. Its individual page was initially inaccessible. This may overlap the eight-color period classification, so provisionally exclude the long-cycle question from new-result counts until its precise scope is confirmed. The exact nine/ten-color arguments and finite certificate are retained.

Source: Ferme–Mesarič Štesl [On packing total coloring](https://arxiv.org/abs/2508.08691), §5. For every n>=14,
    
    χ''_ρ(C_n)=8  iff  n∈27 N₀ + 53 N₀.

In particular every n>=1352 has value 8 (the two-generator Frobenius formula), and below this all eight-color cases are characterized. The remaining values are exactly 10 for n=14,16, and 9 for every other n>=14 outside the semigroup, as proved in the final section. This is a finite-state proof with executable certificate, independently reproduced, not an assumption from checking some bounded list of cycles.

The total graph of C_n is the square of the cycle on L=2n elements (alternate vertices and edges). The circular packing condition for color i is that consecutive occurrences of that color around the cycle have forward gap at least 2i+1. This equivalence also holds when there is only one occurrence of the color, since L>=28>16 for all eight colors (repeating the period creates no short gap). Thus such colorings correspond exactly to length-L closed walks in the cooldown automaton for eight colors, where c_i∈{0,...,2i}, color i may be appended only when c_i=0, and its cooldown becomes 2i while all other positive cooldowns decrement once.

Let F_l be the set reachable at length l from the all-zero state. All states of a periodic word occur in F_115: choose the appropriate phase 115 steps earlier, start from the all-zero readiness state, and read the legal periodic word. All cooldowns synchronize with the periodic state after at most 16 steps because any older unused color has cooled to zero and any used color's cooldown depends only on its most recent occurrence. Hence every periodic state lies in this reachable set. The finite recurrence below proves F_115=F_116, so the set is forward closed.

We compute the strongly connected components (SCCs) on this fixed reachable graph. There is exactly one cyclic SCC, with 424 states and 468 internal edges. One special state z=16289561, in the mixed-radix encoding given below, can be removed leaving its SCC acyclic. Therefore every nonempty closed walk in the SCC visits z and is a concatenation of first-return walks at z. The exact possible lengths of these excursions are {54,106,107,108}. The recurrence below proves this via a finite reachability test until extinction, while recording all return lengths.

Every even-length closed walk thus has an even number of length-107 excursions. Since 108=2·54 and 2·107=2·54+106, its length belongs to 54 N₀+106 N₀. Conversely the two excursions of lengths 54 and 106 both start and end at z and may be concatenated in arbitrary nonnegative numbers, yielding every positive length in that semigroup. Dividing by two proves the characterization of cycle orders. The lower bound 8 for n>=14 was established in [PathsAndInfiniteFamilies](PathsAndInfiniteFamilies.md); hence existence of an eight-coloring here is equivalent to value exactly 8, and no other eight-color cases are possible.

## Exact finite certificate

Encode each cooldown tuple with weights w_i=(1,3,15,105,945,10395,135135,2027025), radices (3,5,7,9,11,13,15,17). The following is a fully deterministic finite graph verification using only integers, sets and elementary graph operations. SCC DFS is explicitly iterative so no recursion-depth issue arises. It checks the fixed set, sole cyclic SCC, acyclicity after deletion and complete first-return lengths.

```python
from collections import deque
W = [1,3,15,105,945,10395,135135,2027025]
R = [3,5,7,9,11,13,15,17]
def edges(v):
    c = [(v//W[i])%R[i] for i in range(8)]
    base = v-sum(W[i] for i in range(8) if c[i]>0)
    return [base+2*(i+1)*W[i] for i in range(8) if c[i]==0]
F = {0}
for _ in range(115):
    F = {y for x in F for y in edges(x)}
assert len(F)==23979
assert {y for x in F for y in edges(x)}==F
adj = {v:edges(v) for v in F}
rev = {v:[] for v in F}
for v in F:
    for w in adj[v]: rev[w].append(v)

# Kosaraju, iterative postorder and reverse exploration.
seen, order = set(), []
for x in F:
    if x in seen: continue
    seen.add(x)
    stack=[(x,0)]
    while stack:
        v,i=stack[-1]
        if i==len(adj[v]):
            order.append(v); stack.pop(); continue
        stack[-1]=(v,i+1)
        y=adj[v][i]
        if y not in seen:
            seen.add(y); stack.append((y,0))
seen=set()
cyclic=[]
for x in reversed(order):
    if x in seen: continue
    C={x}; seen.add(x); stack=[x]
    while stack:
        v=stack.pop()
        for y in rev[v]:
            if y not in seen:
                seen.add(y); C.add(y); stack.append(y)
    if len(C)>1 or x in adj[x]: cyclic.append(C)
assert len(cyclic)==1
C=cyclic[0]
assert len(C)==424
A={x:[y for y in adj[x] if y in C] for x in C}
assert sum(map(len,A.values()))==468
z=16289561
assert z in C

# Kahn topological elimination after deleting z.
D=C-{z}
indeg={x:0 for x in D}
for x in D:
    for y in A[x]:
        if y in D: indeg[y]+=1
Q=deque(x for x in D if indeg[x]==0)
removed=0
while Q:
    x=Q.popleft(); removed+=1
    for y in A[x]:
        if y in D:
            indeg[y]-=1
            if indeg[y]==0: Q.append(y)
assert removed==423

# First-return reachability, discarding returning paths.
F={z}; lengths=set(); l=0
while F:
    l+=1
    N={y for x in F for y in A[x]}
    if z in N: lengths.add(l); N.remove(z)
    F=N
assert lengths=={54,106,107,108}
assert l==108
```

For direct checks on the constructive direction, one return word of length 54 is

    571234162183124157132164123185124136127154213812614321

and one of length 106 is

    5712341621831245172163142158132146123517214312865132147123156128314217532164123185124136127154213812614321

(both take z to z). Independent JS graph reconstruction reproduced the fixed-set size, SCC counts, topological elimination count and excursion lengths exactly. This certificate plus the mathematical reduction treats every cycle length, not just finitely many tested n. Lean and external review pending.

## Complete classification of the remaining long cycles

For n>=14 not in the semigroup, the preceding result excludes eight colors. We give nine-color upper bounds for every n≥19 and n=15,17,18, and prove exact value ten for n=14,16.

Use the same cooldown automaton with nine colors (append radix 19 and the next mixed-radix weight 34459425), now with common coded state z₉=1121385. For every n=19,...,37 the following word of length 2n returns z₉ to itself in the nine-color automaton:

    19: 12816421351271432198123145126137124153
    20: 1281641231571241362189123145126137124153
    21: 128196142135127143162189123145126137124153
    22: 12816912351421731261542189123145126137124153
    23: 1281641291351241731261542189123145126137124153
    24: 128164123195124136127153142189123145126137124153
    25: 12816421351297142136125143127189123145126137124153
    26: 1286143172159321641231571241362189123145126137124153
    27: 128164132157123196142135127143162189123145126137124153
    28: 12816412315712413612815421371261432198123145126137124153
    29: 1281641231571241361281532147123165142189123145126137124153
    30: 128164123157124136128193154127316214532189123145126137124153
    31: 12816412315712413612819312451721361241532189123145126137124153
    32: 1281641231571241361281531297142135126143127189123145126137124153
    33: 128164123157124136128154213912614321571231462189123145126137124153
    34: 12816412315712413612815312471921351241631271542189123145126137124153
    35: 1281641231571241361281531247192135124163127154132189123145126137124153
    36: 128164123157124136128153214712613912451321761231542189123145126137124153
    37: 12816412315712413612815312417912315612813421751231462198123145126137124153

Every n>=19 is a nonnegative sum of numbers from [19,37]: the interval is the base, and for n>=38 subtract 19 and induct. Thus concatenating these return loops yields a valid cyclic nine-color word of length 2n for every n>=19. For n=15,17,18 use respectively

    123145127136142153128147132169
    1231451261371241851231641271532198
    123145126137142158123146127135142189

which satisfy all circular gaps directly. The two ten-color upper bounds for n=14,16 are respectively
    
    123145126137124153128164219 [10]
    1231451261371241532186123147219 [10]

where [10] is a single symbol of color ten. Each word's circular validity and each of the 19 return walks above have been independently checked by exact integer arithmetic. A short verifier is:

```python
def valid(w):
    L=len(w)
    return all(w[i]!=w[j] or min(j-i,L-j+i)>=2*w[i]+1
               for i in range(L) for j in range(i+1,L))
# For a displayed nine-symbol word:
# w=list(map(int,word)); assert len(w)==2*n and valid(w)
# For a ten-symbol word:
# w=list(map(int,prefix))+[10]; assert len(w)==2*n and valid(w)
def returns_nine(w):
    rad=[3,5,7,9,11,13,15,17,19]
    mult=[1]
    for t in rad[:-1]: mult.append(mult[-1]*t)
    c=[(1121385//mult[i])%rad[i] for i in range(9)]
    initial=c[:]
    for a in w:
        i=a-1
        if c[i]!=0: return False
        c=[max(v-1,0) for v in c]; c[i]=2*a
    return c==initial
```

For n=16, circular length L=32, any nine-color word has at most sum_{i=1}^9 floor(32/(2i+1))=31 positions covered, impossible. For n=14, L=28, the same capacity sum is exactly 28, so every color must attain capacity. In particular color 1 occurs exactly nine times, with cyclic gaps eight of size 3 and one of size 4, since each is at least 3 and their sum is 28. Rotate the word so the size-4 gap is last; the positions of color 1 are 0,3,6,9,12,15,18,21,24. They meet every residue modulo 7. Color 3 occurs exactly four times with all cyclic gaps exactly 7, hence consists of one complete residue class modulo 7. It must then overlap color 1, a contradiction. Thus nine colors also fail at n=14, and the ten-color words are sharp.

Combining all parts, the exact formula for n>=14 is

    χ''_ρ(C_n) = 8,  if n belongs to 27 N₀+53 N₀;
                 10, if n is 14 or 16;
                 9,  otherwise.

For n<14 retain the exact small-cycle values from the source; the open long-cycle calculation is now complete.
