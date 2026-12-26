# Exactly which long cycles admit an eight-color packing total coloring

Source: Ferme–Mesarič Štesl [On packing total coloring](https://arxiv.org/abs/2508.08691), §5. For every n>=14,
    
    χ''_ρ(C_n)=8  iff  n∈27 N₀ + 53 N₀.

In particular every n>=1352 has value 8 (the two-generator Frobenius formula), and below this all eight-color cases are characterized. The exact values among the exceptional cycles requiring more colors remain separate. This is a finite-state proof with executable certificate, independently reproduced, not an assumption from checking some bounded list of cycles.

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
