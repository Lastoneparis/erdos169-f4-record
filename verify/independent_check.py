#!/usr/bin/env python3
"""
Second, deliberately different implementation of the certificate check for a cone-surgery set
    B = (K ∪ E(X)) \\ E(U),   K = K(S,55),   positive-integer set = B + 1.
Nothing is imported from e169_cone_surgery.py.  Only numpy and the standard library are used.

Differences from the first implementation
  * membership is decided by walking the base-55 digits of every integer in the box (the first code marks
    x*55^m + K_m constructively);
  * the box condition uses array slices (no numba loops);
  * the sum is bounded from below with exact integer arithmetic and elementary cone bounds
        55/(34 (z+1)) <= C(z) <= 1/(z+1) + 21/(34 z)
    applied after expanding each cone to a fixed depth (no moment series, no mpmath).

usage:  python independent_check.py X.txt U.txt
"""
import sys, time
import numpy as np

B = 55
S = (0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47)
R = (7, 29, 40, 51)
SCALE = 10 ** 40


def modular_checks():
    Sset = set(S)
    for x in S:                                              # (A)
        for D in range(1, B):
            assert not all(((x + i * D) % B) in Sset for i in range(4)), "S is not 4-free mod 55"
    SR = Sset | set(R)                                       # (B)
    for x0 in range(B):
        for D in range(B):
            t = [(x0 + i * D) % B for i in range(4)]
            if all(v in SR for v in t) and any(v in R for v in t):
                assert t[1] in R or t[2] in R, f"interior-hit fails for {t}"


def classify(N, X, U):
    """Return boolean arrays over [0, N]: inAll = K ∪ E(X), inDel = E(U), by digit walking."""
    y = np.arange(N + 1, dtype=np.int64)
    digit_ok = np.zeros(B, dtype=bool); digit_ok[list(S)] = True
    low_ok = np.ones(N + 1, dtype=bool)                      # all digits below position m are in S
    inX = np.zeros(N + 1, dtype=bool); inU = np.zeros(N + 1, dtype=bool)
    Xs = np.array(sorted(X), dtype=np.int64); Us = np.array(sorted(U), dtype=np.int64)
    prefix = y.copy()
    while True:
        inX |= low_ok & np.isin(prefix, Xs)
        inU |= low_ok & np.isin(prefix, Us)
        if not prefix.any():
            break
        low_ok &= digit_ok[prefix % B]
        prefix //= B
    inK = low_ok                                             # every digit in S
    return inK | inX, inU


def box_condition(X, U):
    N = 3 * max(X)
    inAll, inDel = classify(N, X, U)
    live = inAll & ~inDel                                    # the set B inside the box
    bad = 0
    for x in X:
        # x at index 1: (x-d, x, x+d, x+2d), d = 1..x          x at index 2: (x-2d, x-d, x, x+d), d = 1..x//2
        a = inAll[x - 1::-1][:x]; c = inAll[x + 1:2 * x + 1]; e = inAll[x + 2:3 * x + 1:2]
        full = a & c & e
        if full.any():
            hit = inDel[x - 1::-1][:x] | inDel[x + 1:2 * x + 1] | inDel[x + 2:3 * x + 1:2] | inDel[x]
            bad += int((full & ~hit).sum())
        h = x // 2
        if h:
            a = inAll[x - 2::-2][:h]; c = inAll[x - 1::-1][:h]; e = inAll[x + 1:x + h + 1]
            full = a & c & e
            if full.any():
                hit = inDel[x - 2::-2][:h] | inDel[x - 1::-1][:h] | inDel[x + 1:x + h + 1] | inDel[x]
                bad += int((full & ~hit).sum())
    return bad, int(live.sum()), N


def k_level(m):
    E = [0]
    for j in range(m):
        E = [t * B ** j + e for t in S for e in E]
    return E


def cone_bounds(z, depth, K):
    """Integer lower and upper bounds of SCALE * C(z): exact terms for levels 0..depth, elementary bounds beyond."""
    lo = up = 0
    for m in range(depth + 1):
        base = z * B ** m + 1
        for t in K[m]:
            q = SCALE // (base + t)
            lo += q; up += q + 1
    # levels m > depth:  rho^(depth+1)/(1-rho) * [1/(z+1), 1/z],  rho = 21/55, 1/(1-rho) = 55/34
    num = 21 ** (depth + 1) * 55; den = 55 ** (depth + 1) * 34
    lo += (SCALE * num) // (den * (z + 1))
    up += (SCALE * num) // (den * z) + 1
    return lo, up


def sum_lower_bound(X, U):
    K = [k_level(m) for m in range(6)]
    lo = up = 0
    for yv in K[2]:                                           # K below 55^2: exact terms
        q = SCALE // (yv + 1); lo += q; up += q + 1
    for w in K[3]:                                            # K = K_2 ⊔ ⨆_{w in K, 55^2 <= w < 55^3} E(w)
        if w >= B ** 2:
            a, b_ = cone_bounds(w, 2, K); lo += a; up += b_
    HK = (lo, up)
    glo = gup = 0
    for x in X:
        d = 5 if x < 1000 else (4 if x < 30000 else (3 if x < 10 ** 6 else 2))
        a, b_ = cone_bounds(x, d, K); glo += a; gup += b_
    for u in U:
        d = 5 if u < 1000 else (4 if u < 30000 else (3 if u < 10 ** 6 else 2))
        a, b_ = cone_bounds(u, d, K); glo -= b_; gup -= a
    return HK, (glo, gup)


def fmt(n):
    s = str(n).rjust(41, "0")
    return s[:-40] + "." + s[-40:-18]


def main():
    X = sorted(set(int(v) for v in open(sys.argv[1]).read().split()))
    U = sorted(set(int(v) for v in open(sys.argv[2]).read().split()))
    t0 = time.time()
    modular_checks(); print("modular checks (A), (B): ok")
    Sset = set(S)
    assert all(x % B in R for x in X), "a tip has a last digit outside R"
    for u in U:
        v = u; assert u > 0
        while v:
            assert v % B in Sset, "a deleted prefix is not in K"; v //= B
    Us = set(U)
    for u in U:
        v = u // B
        while v:
            assert v not in Us, "deleted prefixes are not prefix-free"; v //= B
    print(f"list checks (C): ok  ({len(X)} tips, {len(U)} deleted cones)")
    bad, nlive, N = box_condition(X, U)
    print(f"box condition (D) on [0, {N}]: unhit progressions = {bad}; |B ∩ box| = {nlive}   [{time.time() - t0:.0f}s]")
    HK, G = sum_lower_bound(X, U)
    print(f"H(K+1)  in [{fmt(HK[0])}, {fmt(HK[1])}]")
    print(f"gain    in [{fmt(G[0])}, {fmt(G[1])}]")
    print(f"H(B+1)  in [{fmt(HK[0] + G[0])}, {fmt(HK[1] + G[1])}]   [{time.time() - t0:.0f}s]")
    print("ALL CHECKS PASSED" if bad == 0 else "*** FAILED ***")
    sys.exit(0 if bad == 0 else 1)


if __name__ == "__main__":
    main()
