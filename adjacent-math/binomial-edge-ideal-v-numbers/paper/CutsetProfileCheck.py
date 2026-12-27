"""Verification of explicit cutset-profile formulas for Liwski's v^- and v^+.
Pure Python; compares against enumerating all cutsets and independent
singletons/pairs according to Definitions 3.2--3.5 of arXiv:2610.18213.
"""
from itertools import combinations


def subsets(xs):
    xs = tuple(xs)
    for mask in range(1 << len(xs)):
        yield frozenset(xs[i] for i in range(len(xs)) if mask >> i & 1)


def partitions(xs):
    xs = tuple(xs)
    if not xs:
        yield ()
    else:
        x = xs[0]
        for P in partitions(xs[1:]):
            yield (frozenset([x]),) + P
            for i in range(len(P)):
                yield P[:i] + (P[i] | {x},) + P[i+1:]


def components(N, X):
    X = set(X)
    C = []
    while X:
        x = X.pop()
        Cx, todo = {x}, [x]
        while todo:
            y = todo.pop()
            Z = N[y] & X
            X -= Z
            Cx |= Z
            todo.extend(Z)
        C.append(frozenset(Cx))
    return tuple(C)


def cutset(N, R):
    V = frozenset(range(len(N)))
    C = components(N, V - R)
    return bool(C) and all(sum(bool(N[x] & c) for c in C) >= 2 for x in R)


def all_cutsets(N):
    return tuple(R for R in subsets(range(len(N))) if cutset(N, R))


def locally_valid(N, C, A):
    for c in C:
        is_clique = all(c - {x} <= N[x] for x in c)
        a = A & c
        if not is_clique:
            if not a or len(components(N, a)) != 1:
                return False
            if any(not (N[x] & a) for x in c - a):
                return False
    return True


def profile_list(N, S, C):
    """Precompute all profiles with connected surviving old components,
    requiring noncomplete components to survive. No support is supplied."""
    V = frozenset(range(len(N)))
    k = len(C)
    base_active = frozenset(i for i,c in enumerate(C)
                            if any(not (c - {x} <= N[x]) for x in c))
    optional = frozenset(range(k)) - base_active
    out = {}
    for B in subsets(S):
        D = components(N, B)
        labels_B = {x: k+j for j, b in enumerate(D) for x in b}
        for active0 in subsets(optional):
            active = base_active | active0
            labels = sorted(active) + list(range(k, k+len(D)))
            for P in partitions(labels):
                if not P:
                    continue
                block = {z: t for t, p in enumerate(P) for z in p}
                F = {}
                for i in active:
                    F[i] = frozenset(x for x in C[i]
                                     if all(block[labels_B[y]] == block[i] for y in N[x] & B))
                if any(not F[i] or len(components(N, F[i])) != 1 for i in active):
                    continue
                F.update({k+j: dj for j, dj in enumerate(D)})
                Yparts = frozenset(frozenset().union(*(F[i] for i in p)) for p in P)
                Y = frozenset().union(*Yparts)
                if Yparts != frozenset(components(N, Y)):
                    continue
                R = V - Y
                if not all(sum(bool(N[x] & c) for c in Yparts) >= 2 for x in R):
                    continue
                merges = frozenset(frozenset(i for i in p if i < k) for p in P
                                   if any(i < k for i in p))
                # Unique profile for a cutset avoiding the given A.
                assert R not in out
                out[R] = merges
    return out


def direct_projection(N, C, R):
    # Given A locally valid, each surviving C_i is connected, so
    # this is a partition of the active indices.
    V = frozenset(range(len(N)))
    return frozenset(frozenset(i for i,c in enumerate(C) if q & c)
                     for q in components(N, V-R) if any(q & c for c in C))


def all_supports_and_profiles(N, CUT, S):
    C = components(N, set(range(len(N))) - S)
    nice = frozenset(R for R in CUT if R != S and
                     all(len(q) <= 1 for q in direct_projection(N, C, R)))
    global_profiles = profile_list(N, S, C)
    assert all(R in CUT for R in global_profiles)
    out = {}
    for A in subsets(set(range(len(N))) - S):
        if not locally_valid(N, C, A):
            assert any(not (R & A) for R in nice)
            continue
        profiles = {R:P for R,P in global_profiles.items() if not R & A}
        assert set(profiles) == {R for R in CUT if not R & A}
        assert all(profiles[R] == direct_projection(N, C, R) for R in profiles)
        good = all(R == S or any(len(q) >= 2 for q in ps) for R,ps in profiles.items())
        assert good == all(bool(A & R) for R in nice)
        if good:
            out[A] = profiles
    return C, out


def formula_bounds(N, CUT, S):
    C, good = all_supports_and_profiles(N, CUT, S)
    low = min(map(len, good))
    high = 10**9
    for A, profiles in good.items():
        if len(A) >= high:
            continue
        J = [i for i, c in enumerate(C) if A & c]
        for E in subsets(combinations(J, 2)):
            if any(not any(i in q and j in q for q in P for i,j in E)
                   for R,P in profiles.items() if R != S):
                continue
            cost = sum(max(len(A & c), sum(i in e for e in E)) for i,c in enumerate(C))
            high = min(high, cost)
    return low, high


def original_bounds(N, CUT, S):
    V = frozenset(range(len(N)))
    C = components(N, V - S)
    others = [R for R in CUT if R != S]
    nice = [R for R in others if all(len(q) <= 1 for q in direct_projection(N, C, R))]
    low = min(len(A) for A in subsets(V-S) if all(A & R for R in nice))
    atoms = [frozenset([x]) for x in V-S]
    atoms += [frozenset([x,y]) for x,y in combinations(V-S, 2)
              if not any({x,y} <= c for c in C)]
    covers = []
    for a in atoms:
        mask = 0
        for j,R in enumerate(others):
            if R & a or (len(a) == 2 and any(a <= q for q in components(N, V-R))):
                mask |= 1 << j
        covers.append((mask,len(a)))
    full = (1 << len(others)) - 1
    best = 1 + sum(map(len, atoms))

    def run(i, covered, weight):
        nonlocal best
        if weight >= best:
            return
        if covered == full:
            best = weight
            return
        for j in range(i, len(covers)):
            m,w = covers[j]
            if covered | m != covered:
                run(j+1,covered|m,weight+w)
    run(0,0,0)
    return low,best


def adjacency(n, E):
    N = [set() for _ in range(n)]
    for i,j in E:
        N[i].add(j)
        N[j].add(i)
    return N


if __name__ == '__main__':
    nGraphs, nCuts = 0,0
    for n in range(1,6):
        for E in subsets(combinations(range(n),2)):
            N = adjacency(n,E)
            if len(components(N, range(n))) != 1:
                continue
            nGraphs += 1
            CUT = all_cutsets(N)
            for S in CUT:
                a = formula_bounds(N,CUT,S)
                b = original_bounds(N,CUT,S)
                assert a == b, (N,S,a,b)
                nCuts += 1
    print('Connected labelled graphs of order at most 5:',nGraphs)
    print('Fixed cutsets with all support/profile and exact bound checks:',nCuts)
    N = adjacency(9,[(i,(i+1)%9) for i in range(9)])
    CUT = all_cutsets(N)
    for S in [frozenset([0,3,6]),frozenset([0,2,7])]:
        a = formula_bounds(N,CUT,S)
        b = original_bounds(N,CUT,S)
        assert a == b, (S,a,b)
        print('C9, zero-based S =',sorted(S),'v-, v+ =',a)
