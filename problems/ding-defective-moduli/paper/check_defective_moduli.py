#!/usr/bin/env python3
"""Exact independent checks for Ding §7(3), no external packages."""

def fib(m):
    a, b = 0, 1
    f = []
    while not f or (a, b) != (0, 1):
        f.append(a)
        a, b = b, (a + b) % m
    return f

def carry(m, q, f):
    if q == 0:
        return {0}
    a = []
    n = q
    while n:
        a.append(n % m)
        n //= m
    e = len(a) - 1
    W = lambda j: f[j % len(f)]
    B = sum(x * W(j) for j, x in enumerate(a)) % m
    S = {(0, 0)}
    for j in range(e):
        N = set()
        for c, s in S:
            for c1 in (0, 1):
                if (c1 == 0 and a[j] + c < m) or (c1 == 1 and a[j] + c > 0):
                    N.add((c1, (s + c1 * W(j + 1)) % m))
        S = N
    return {(B + s - W(e + 2) + r) % m for c, s in S for r in set(f)}

def ruler(m, q, f):
    if q == 0:
        return {0}
    M = m
    while M <= q:
        M *= m
    A = [0]
    for i in range(1, M):
        r = 0
        j = i
        while j % m == 0:
            r += 1
            j //= m
        A.append((f[(r + 2) % len(f)] - 1) % m)
    # Positions 1,...,M; the multiple M is a placeholder.
    B = A[1:] + [0]
    C = [0]
    for a in B + B:
        C.append(C[-1] + a)
    ans = set()
    R = {(a - 1) % m for a in f}
    for k in range(M):
        delta = C[k + q] - C[k]
        if k + q >= M:
            ans.update((delta + x) % m for x in R)
        else:
            ans.add(delta % m)
    return ans

def burr(m):
    while m % 5 == 0:
        m //= 5
    if m in (1, 2, 4, 6, 7, 14):
        return True
    while m % 3 == 0:
        m //= 3
    return m == 1

def main():
    mods = 0
    offsets = 0
    for m in range(2, 501):
        f = fib(m)
        assert (len(set(f)) == m) == burr(m), m
        mods += 1
        if m <= 30:
            for q in range(min(100, m*m + 2*m) + 1):
                assert carry(m, q, f) == ruler(m, q, f), (m, q)
                offsets += 1
    for m, q in [(8, 576), (11, 1), (12, 1), (12, 2), (12, 143)]:
        f = fib(m)
        a = carry(m, q, f)
        assert a == ruler(m, q, f)
        print('sample', m, q, sorted(a))
        offsets += 1
    print('OK', mods, 'Burr moduli;', offsets, 'exact difference-set comparisons')

if __name__ == '__main__':
    main()
