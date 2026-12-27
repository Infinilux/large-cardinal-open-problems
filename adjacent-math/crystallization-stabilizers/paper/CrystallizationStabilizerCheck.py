"""Independent finite graph sanity checks for CrystallizationStabilizersUnbounded.md.
Does not verify the cited PL operations; those are established mathematically.
Python standard library only.
"""
from collections import Counter
from itertools import combinations
from math import lcm
import random


def module(n, b, group):
    N = 2*b
    P = [v ^ 1 for v in range(N)]
    Q = [(v-1 if v%2==0 else v+1)%N for v in range(N)]
    return {v: tuple((P if c in group else Q)[v] for c in range(n+1))
            for v in range(N)}


def components(G, colors):
    pending = set(G)
    result = []
    while pending:
        v = pending.pop()
        comp = {v}
        stack = [v]
        while stack:
            adj = G[stack.pop()]
            for w in (adj[c] for c in colors):
                if w in pending:
                    comp.add(w)
                    pending.remove(w)
                    stack.append(w)
        result.append(comp)
    return result


def check_crystallization_graph(G):
    colors = range(len(next(iter(G.values()))))
    for v, adj in G.items():
        assert all(w != v and G[w][c] == v for c,w in enumerate(adj))
    for c in colors:
        assert len(components(G, tuple(d for d in colors if d != c))) == 1


def sum_at(G, v, H, w):
    # Tag the two disjoint vertex sets, then delete a vertex of each.
    g = {(0,x): [(0,y) for y in adj] for x,adj in G.items()}
    h = {(1,x): [(1,y) for y in adj] for x,adj in H.items()}
    left, right = g.pop((0,v)), h.pop((1,w))
    result = g | h
    for c,(x,y) in enumerate(zip(left,right)):
        result[x][c] = y
        result[y][c] = x
    # Relabel for simple comparison with graph size.
    inds = {x:k for k,x in enumerate(result)}
    R = {inds[x]: tuple(inds[y] for y in adj) for x,adj in result.items()}
    return R, {x: inds[(0,x)] for x in G if x != v}


def two_lengths(G, i, j):
    C = components(G, (i,j))
    assert all(len(comp)%2 == 0 for comp in C)
    return Counter(len(comp)//2 for comp in C)


def permutation_order(G,i,j):
    # Calculate directly by tracing the composition cycles, independently
    # of two-colored connected components.
    perm = {v: G[G[v][j]][i] for v in G}
    todo = set(perm)
    result = 1
    while todo:
        v = todo.pop()
        u = perm[v]
        k = 1
        while u != v:
            assert u in todo
            todo.remove(u)
            u = perm[u]
            k += 1
        result = lcm(result,k)
    return result


def test_one_sum(G, H, v, w, i, j):
    a = next(len(c)//2 for c in components(G, (i,j)) if v in c)
    r = next(len(c)//2 for c in components(H, (i,j)) if w in c)
    expected = two_lengths(G,i,j) + two_lengths(H,i,j)
    expected[a] -= 1
    expected[r] -= 1
    expected[a+r-1] += 1
    R, old = sum_at(G,v,H,w)
    assert len(R) == len(G)+len(H)-2
    check_crystallization_graph(R)
    assert two_lengths(R,i,j) == +expected
    assert permutation_order(R,i,j) == lcm(*list((+expected).keys()))
    return R, old


def tests():
    rng = random.Random(37195)
    count = families = 0
    for n in range(3,7):
        # A general synthetic contracted colored graph as initial graph;
        # we do not claim arbitrary such graphs are gems.
        nonbipartite = {0:(1,2,3),1:(0,3,2),2:(3,0,1),3:(2,1,0)}
        nonbipartite = {v:tuple(adj[c%3] for c in range(n+1))
                        for v,adj in nonbipartite.items()}
        check_crystallization_graph(nonbipartite)
        for i,j in combinations(range(n+1),2):
            same = {i,j}
            split = {i,next(c for c in range(n+1) if c not in {i,j})}
            for b in range(1,8):
                for I in (same,split):
                    H = module(n,b,I)
                    check_crystallization_graph(H)
                    expected = Counter({1:b}) if I==same else Counter({b:1})
                    assert two_lengths(H,i,j) == expected
                    for G in (module(n,1,same), module(n,4,split), nonbipartite):
                        v = rng.choice(list(G))
                        w = rng.choice(list(H))
                        test_one_sum(G,H,v,w,i,j)
                        count += 1
            for G in (module(n,1,same), module(n,3,split), nonbipartite):
                G0,_ = test_one_sum(G,module(n,2,same),next(iter(G)),0,i,j)
                c0,c1 = components(G0,(i,j))[:2]
                a,b = len(c0)//2,len(c1)//2
                v0,v1 = min(c0),min(c1)
                for m in range(max(a,b,2),max(a,b,2)+8):
                    H0,old = test_one_sum(G0,module(n,m-a+1,split),v0,0,i,j)
                    H1,_ = test_one_sum(H0,module(n,m+2-b,split),old[v1],0,i,j)
                    assert len(H1) == 4*m+len(G0)-2*a-2*b+2
                    assert two_lengths(H1,i,j)[m] >= 1
                    assert two_lengths(H1,i,j)[m+1] >= 1
                    assert permutation_order(H1,i,j) % (m*(m+1)) == 0
                    families += 1
    print(f"OK: {count} single sums, {families} full families with specified integer m")


if __name__ == '__main__':
    tests()
