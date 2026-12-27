#!/usr/bin/env python3
"""O(n k)-time, O(n)-space k-admissible matching profile of a tree.

The implementation uses only the standard library.  The optional --check
independently tests it using the literal partition definition on every
nonisomorphic tree through a requested order, without dependencies.
"""
import argparse
from itertools import combinations

NEG = -1  # all achievable matching cardinalities are nonnegative

def root_tree(n, edges):
    if n < 1:
        raise ValueError("a tree has at least one vertex")
    edges = list(edges)
    if len(edges) != n - 1:
        raise ValueError("a tree has n-1 edges")
    adj = [[] for _ in range(n)]
    seen_edges = set()
    for a, b in edges:
        if not (0 <= a < n and 0 <= b < n) or a == b:
            raise ValueError("invalid tree edge")
        e = (min(a,b), max(a,b))
        if e in seen_edges:
            raise ValueError("duplicate edge")
        seen_edges.add(e)
        adj[a].append(b)
        adj[b].append(a)
    children = [[] for _ in range(n)]
    parent = [-2] * n
    parent[0] = -1
    order = [0]
    for v in order:
        for w in adj[v]:
            if w == parent[v]:
                continue
            if parent[w] != -2:
                raise ValueError("not a tree")
            parent[w] = v
            children[v].append(w)
            order.append(w)
    if len(order) != n:
        raise ValueError("not a connected tree")
    return children, order

def matching_number_rooted(children, order):
    n = len(order)
    free = [0] * n
    blocked = [0] * n
    for v in reversed(order):
        base = sum(free[w] for w in children[v])
        blocked[v] = base
        free[v] = base + max([0] + [
            1 + blocked[w] - free[w] for w in children[v]
        ])
    return free[0]

def merge_max(out, a, b, shift=0, gain=0):
    """Max-plus convolution into out, with budget shift and score gain."""
    cap = len(out)
    for i, x in enumerate(a):
        if x == NEG or i + shift >= cap:
            continue
        for j in range(min(len(b), cap - i - shift)):
            y = b[j]
            if y != NEG:
                t = i + j + shift
                out[t] = max(out[t], x + y + gain)

def aim_profile(n, edges, max_k=None):
    """Return [aim(T,1),...,aim(T,max_k)], defaulting max_k to nu(T).

    Vertices are 0,...,n-1.  The one-vertex tree returns [] in the
    default full-profile mode.  Explicit max_k must meet 1<=max_k<=nu(T).
    """
    children, order = root_tree(n, edges)
    nu = matching_number_rooted(children, order)
    if max_k is None:
        K = nu
        if K == 0:
            return []
    else:
        K = max_k
        if not 1 <= K <= nu:
            raise ValueError("require 1 <= k <= matching number")
    sizes = [1] * n
    tabs = [None] * n
    for v in reversed(order):
        # exact-conflict-budget arrays:
        # U = v unmatched; P = v matched to parent (not counted here);
        # C = v matched to exactly one processed child.
        # During a merge P also represents a finally matched-to-child v
        # for which the selected child has not yet been encountered.
        U, P, C = [0], [0], [NEG]
        size = 1
        for w in children[v]:
            WU, WP, WC = tabs[w]
            size += sizes[w]
            L = min(K, size)
            NU, NP, NC = [NEG]*L, [NEG]*L, [NEG]*L
            # Edge v-w not selected; it costs one conflict exactly
            # when both endpoints are matched.
            merge_max(NU, U, WU)
            merge_max(NU, U, WC)
            merge_max(NP, P, WU)
            merge_max(NP, P, WC, shift=1)
            merge_max(NC, C, WU)
            merge_max(NC, C, WC, shift=1)
            # Select v-w: previous prefix had no selected child;
            # child w is matched to its parent. Count this edge just here.
            merge_max(NC, P, WP, gain=1)
            U, P, C = NU, NP, NC
            tabs[w] = None
        sizes[v] = size
        tabs[v] = (U, P, C)
    U, _, C = tabs[0]
    best, result = 0, []
    for b in range(K):
        best = max(best, U[b], C[b])
        result.append(best)
    return result

def aim(n, edges, k):
    return aim_profile(n, edges, k)[-1]

def aim_sage(T, k):
    """Adapter for a Sage Graph with arbitrary hashable vertex labels."""
    vs = list(T.vertices(sort=False))
    index = {v: i for i, v in enumerate(vs)}
    edges = [(index[x], index[y]) for x, y in T.edges(labels=False)]
    return aim(len(vs), edges, k)

# Independent brute-force verification, using partitions rather than the
# conflict-forest formula or the dynamic programming recurrence.

def partitions(xs):
    """Enumerate all set partitions of the finite list xs without repetition."""
    if not xs:
        yield ()
        return
    a, *tail = xs
    for p in partitions(tail):
        yield ((a,),) + p
        for j in range(len(p)):
            yield p[:j] + ((a,) + p[j],) + p[j+1:]

def brute_profile(n, edges):
    edges = [tuple(sorted(e)) for e in edges]
    graph_edges = set(edges)
    by_k = [0] * (n//2 + 1)
    tested_matchings = 0
    tested_partitions = 0
    nu = 0
    for s in range(1, len(edges)+1):
        for M in combinations(edges, s):
            endpoints = {v for e in M for v in e}
            if len(endpoints) != 2*s:
                continue
            nu = max(nu,s)
            tested_matchings += 1
            # Direct condition (c) on every pair of distinct parts.
            max_r = 0
            for P in partitions(list(range(s))):
                tested_partitions += 1
                ok = True
                for i in range(len(P)):
                    for j in range(i+1,len(P)):
                        for a in P[i]:
                            for b in P[j]:
                                if any(tuple(sorted((x,y))) in graph_edges
                                       for x in M[a] for y in M[b]):
                                    ok = False
                                    break
                            if not ok:
                                break
                        if not ok:
                            break
                    if not ok:
                        break
                if ok:
                    max_r = max(max_r,len(P))
            assert max_r > 0
            # By the literal condition (d): s <= r+k-1.
            for k in range(s-max_r+1, len(by_k)):
                by_k[k] = max(by_k[k],s)
    return by_k[1:nu+1], tested_matchings, tested_partitions

def canonical_tree(n, edges):
    adj=[[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    def rooted(v,p):
        return "("+"".join(sorted(rooted(w,v) for w in adj[v] if w!=p))+")"
    # Unrooted tree invariant: the lexicographically smallest of all
    # rooted canonical codes. Equal codes characterize isomorphism.
    return min(rooted(v,-1) for v in range(n))

def unlabeled_trees(N):
    """Generate all nonisomorphic trees, attaching a new leaf successively."""
    trees=[()]
    for n in range(1,N+1):
        yield n,trees
        if n==N:
            return
        nxt={}
        for es in trees:
            for v in range(n):
                new=es+((v,n),)
                nxt.setdefault(canonical_tree(n+1,new),new)
        trees=list(nxt.values())

def check_through(N):
    totals = [0,0,0]
    for n,trees in unlabeled_trees(N):
        counts = [0,0,0]
        for es in trees:
            expected,nm,np=brute_profile(n,es)
            got=aim_profile(n,es)
            assert got==expected, (n,es,got,expected)
            for k,val in enumerate(expected,1):
                assert aim(n,es,k)==val, (n,es,k,val)
            counts[0]+=1
            counts[1]+=nm
            counts[2]+=np
        print(f"n={n}: trees={counts[0]}, matchings={counts[1]}, "
              f"partitions={counts[2]}", flush=True)
        totals=[a+b for a,b in zip(totals,counts)]
    print("all exact original-definition checks passed:",totals,flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",type=int,metavar="MAX_N")
    args=parser.parse_args()
    if args.check is not None:
        check_through(args.check)
    else:
        path=[(i,i+1) for i in range(9)]
        print("P10 profile:",aim_profile(10,path))
