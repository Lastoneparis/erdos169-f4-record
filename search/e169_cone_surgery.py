#!/usr/bin/env python3
"""
Erdős problem #169, k = 4: cone surgery on Walker's base-55 Kempner set.

    K      = K(S, 55)   non-negative integers whose base-55 digits all lie in S (offsets; the set of
                        positive integers is K + 1)
    E(z)   = { z*55^m + t : m >= 0, t in K, t < 55^m }        "cone" below the prefix z
    B      = (K  ∪  E(X))  \\  E(U)                             X = inserted tips, U = deleted prefixes
    H(B+1) = H(K+1) + sum_{x in X} C(x) - sum_{u in U} C(u),   C(z) = sum_{y in E(z)} 1/(y+1)

Certificate checked by `verify` (see the report for the proofs):
  (A) S has no 4-term progression modulo 55 with difference not divisible by 55;
  (B) R = {7, 29, 40, 51}: every 4-term progression modulo 55 inside S ∪ R that meets R (difference 0
      allowed) has a term of R at index 1 or 2;
  (C) every x in X has x mod 55 in R; every u in U lies in K \\ {0}; U is prefix-free;
  (D) every 4-term progression inside (K ∪ E(X)) ∩ [0, 3 max X] that has an element of X at index 1 or 2
      contains an element of E(U).
(A)-(D) imply that B, hence B + 1, has no 4-term arithmetic progression.

Commands
  python e169_cone_surgery.py verify X.txt U.txt          exact checks + rigorous enclosure of H(B+1)
  python e169_cone_surgery.py search --xmax 12000000 --cap 8 [--start X.txt U.txt] [--exact-below 200000] --out PREFIX
                                                           tip scan, covering model, local search (integer programme
                                                           through scipy >= 1.9 for the optional exact stage), then verify
Requires numpy, mpmath; numba is used when present (the pure-numpy fallback is slower but equivalent).
"""
import sys, time, argparse
from math import comb
import numpy as np
from mpmath import iv, mp

try:
    import numba as nb
    HAVE_NUMBA = True
except Exception:                                   # pragma: no cover
    HAVE_NUMBA = False

B55 = 55
S55 = (0, 1, 2, 4, 5, 9, 10, 11, 14, 16, 17, 18, 21, 24, 30, 37, 39, 41, 42, 45, 47)
R4 = (7, 29, 40, 51)


# ----------------------------------------------------------------------------------------------------
# finite modular checks
# ----------------------------------------------------------------------------------------------------
def is_kfree_mod(S, b, k=4):
    """Walker's condition: no x, D with b ∤ D and (x + i D) mod b in S for i = 0..k-1."""
    Sset = set(S)
    for x in S:
        for D in range(1, b):
            if all(((x + i * D) % b) in Sset for i in range(k)):
                return False
    return True


def interior_hit_violations(R, S=S55, b=B55, k=4):
    """Progressions mod b inside S ∪ R that meet R but have no R-term at an interior index (should be empty)."""
    R = set(R); SR = set(S) | R; bad = []
    for x0 in range(b):
        for D in range(b):                           # D = 0 included
            t = [(x0 + i * D) % b for i in range(k)]
            if all(v in SR for v in t) and any(v in R for v in t) and not any(v in R for v in t[1:k - 1]):
                bad.append(tuple(t))
    return bad


# ----------------------------------------------------------------------------------------------------
# elements, membership
# ----------------------------------------------------------------------------------------------------
def elements(S, b, m):
    """All a in K(S,b) with a < b^m, sorted (S sorted, 0 in S)."""
    E = [0]
    for j in range(m):
        bj = b ** j
        E = [t * bj + e for t in S for e in E]
    return E


def in_K(y, S=frozenset(S55), b=B55):
    while y:
        if y % b not in S:
            return False
        y //= b
    return True


def k_bitmap(N, S=S55, b=B55):
    """Boolean array of length N+1: membership in K."""
    m = 1
    while b ** m <= N:
        m += 1
    arr = np.zeros(N + 1, dtype=np.bool_)
    E = np.array(elements(S, b, m), dtype=np.int64)
    arr[E[E <= N]] = True
    return arr


def mark_cones(arr, prefixes, value, N, Kpow, b=B55):
    """arr[y] = value for every y in E(p) ∩ [0, N], p in prefixes."""
    for p in prefixes:
        m = 0
        while p * b ** m <= N:
            ys = p * b ** m + Kpow[m]
            arr[ys[ys <= N]] = value
            m += 1


def kpow_tables(N, S=S55, b=B55):
    out = []; m = 0
    while b ** m <= N:
        out.append(np.array(elements(S, b, m), dtype=np.int64)); m += 1
    out.append(np.array(elements(S, b, m), dtype=np.int64))
    return out


# ----------------------------------------------------------------------------------------------------
# progressions through tips (condition D)
# ----------------------------------------------------------------------------------------------------
if HAVE_NUMBA:
    @nb.njit(cache=True, nogil=True)
    def _unhit(inAll, inDel, tips, N):
        """4-APs inside inAll with a tip at index 1 or 2 and no term in inDel. Returns list of 4-tuples."""
        out = []
        for x in tips:
            for d in range(1, x + 1):
                if inAll[x - d] and inAll[x + d] and inAll[x + 2 * d]:
                    if not (inDel[x - d] or inDel[x] or inDel[x + d] or inDel[x + 2 * d]):
                        out.append((x - d, x, x + d, x + 2 * d))
            for d in range(1, x // 2 + 1):
                if inAll[x - 2 * d] and inAll[x - d] and inAll[x + d]:
                    if not (inDel[x - 2 * d] or inDel[x - d] or inDel[x] or inDel[x + d]):
                        out.append((x - 2 * d, x - d, x, x + d))
        return out
else:
    def _unhit(inAll, inDel, tips, N):
        out = []
        for x in tips:
            x = int(x)
            d = np.arange(1, x + 1)
            ok = inAll[x - d] & inAll[x + d] & inAll[x + 2 * d] & ~(inDel[x - d] | inDel[x + d] | inDel[x + 2 * d]) & (not inDel[x])
            out += [(x - int(t), x, x + int(t), x + 2 * int(t)) for t in d[ok]]
            d = np.arange(1, x // 2 + 1)
            ok = inAll[x - 2 * d] & inAll[x - d] & inAll[x + d] & ~(inDel[x - 2 * d] | inDel[x - d] | inDel[x + d]) & (not inDel[x])
            out += [(x - 2 * int(t), x - int(t), x, x + int(t)) for t in d[ok]]
        return out


def box_check(X, U, verbose=True):
    """Condition (D).  Returns the list of unhit progressions (empty list = certificate holds)."""
    X = sorted(X); N = 3 * max(X)
    Kpow = kpow_tables(N)
    inAll = k_bitmap(N)
    mark_cones(inAll, X, True, N, Kpow)
    inDel = np.zeros(N + 1, dtype=np.bool_)
    mark_cones(inDel, U, True, N, Kpow)
    t = time.time()
    bad = _unhit(inAll, inDel, np.array(X, dtype=np.int64), N)
    if verbose:
        print(f"  box [0, {N}]: |K ∪ E(X)| = {int(inAll.sum())}, |E(U)| = {int(inDel.sum())}, "
              f"unhit progressions through tips: {len(bad)}  [{time.time() - t:.0f}s]")
    return list(bad)


def brute_force_all_aps(X, U, N):
    """Theory-free sanity check: number of 4-APs with all four terms in B ∩ [0, N] (must be 0)."""
    Kpow = kpow_tables(N)
    inB = k_bitmap(N)
    mark_cones(inB, X, True, N, Kpow)
    mark_cones(inB, U, False, N, Kpow)
    els = np.flatnonzero(inB).astype(np.int64)
    return _count_all_aps(inB, els, N), len(els)


if HAVE_NUMBA:
    @nb.njit(cache=True, nogil=True)
    def _count_all_aps(inB, els, N):
        cnt = 0
        n = len(els)
        for i in range(n):
            a = els[i]
            for j in range(i + 1, n):
                d = els[j] - a
                if a + 3 * d > N:
                    break
                if inB[a + 2 * d] and inB[a + 3 * d]:
                    cnt += 1
        return cnt
else:
    def _count_all_aps(inB, els, N):
        cnt = 0
        for a in els:
            d = els[els > a] - a
            d = d[a + 3 * d <= N]
            cnt += int((inB[a + 2 * d] & inB[a + 3 * d]).sum())
        return cnt


# ----------------------------------------------------------------------------------------------------
# rigorous sums (mpmath interval arithmetic)
# ----------------------------------------------------------------------------------------------------
def cone_moments_iv(S=S55, b=B55, J=15, mmax=260, prec=260):
    """Enclosures of W_j = sum_{m>=0} (|S|/b)^m E[U_m^j],  U_m = (t+1)/b^m with t uniform on K ∩ [0,b^m).
    U_0 = 1 and U_{m+1} = (s + U_m)/b with s uniform on S, so 0 < U_m <= 1 and the tail m >= mmax lies in
    [0, rho^mmax/(1-rho)]."""
    iv.prec = prec
    n = len(S)
    Es = [iv.mpf(sum(s ** i for s in S)) / n for i in range(J + 1)]
    M = [iv.mpf(1)] * (J + 1)
    rho = iv.mpf(n) / b
    W = [iv.mpf(0)] * (J + 1); w = iv.mpf(1)
    for _ in range(mmax):
        W = [W[j] + w * M[j] for j in range(J + 1)]
        M = [iv.mpf(b) ** (-j) * sum(comb(j, i) * Es[j - i] * M[i] for i in range(j + 1)) for j in range(J + 1)]
        w = w * rho
    tail = (w / (1 - rho)).b
    return [Wj + iv.mpf([0, tail]) for Wj in W]


def cone_weight_iv(z, W):
    """Enclosure of C(z) = sum_{y in E(z)} 1/(y+1) for an integer z >= 2.
    1/(z+U) = (1/z) sum_j (-U/z)^j is alternating with decreasing terms (0 < U <= 1 < z), so the partial sums
    with an odd / even last index are lower / upper bounds."""
    z = iv.mpf(z)
    J = len(W) - 1
    Jodd = J if J % 2 == 1 else J - 1
    lo = sum((-1) ** j * W[j] / z ** (j + 1) for j in range(Jodd + 1))
    up = sum((-1) ** j * W[j] / z ** (j + 1) for j in range(Jodd))          # last index Jodd-1 (even)
    return iv.mpf([lo.a, up.b])


def kempner_sum_iv(W, S=S55, b=B55, D=3):
    """Enclosure of H(K+1): K = (K ∩ [0,b^(D-1))) ⊔ ⨆_{w in K, b^(D-1) <= w < b^D} E(w)."""
    E = elements(S, b, D)
    lo = b ** (D - 1)
    tot = iv.mpf(0)
    for y in E:
        tot += iv.mpf(1) / (y + 1) if y < lo else cone_weight_iv(y, W)
    return tot


def certified_sum(X, U, prec=260, J=15):
    W = cone_moments_iv(J=J, prec=prec)
    HK = kempner_sum_iv(W)
    gain = iv.mpf(0)
    for x in X:
        gain += cone_weight_iv(x, W)
    for u in U:
        gain -= cone_weight_iv(u, W)
    return HK, gain, HK + gain


# ----------------------------------------------------------------------------------------------------
# verification driver
# ----------------------------------------------------------------------------------------------------
def prefix_free(U, b=B55):
    Us = set(U)
    for u in U:
        v = u // b
        while v:
            if v in Us:
                return False
            v //= b
    return True


def verify(X, U, brute_N=3_000_000, verbose=True):
    ok = True
    X = sorted(set(int(x) for x in X)); U = sorted(set(int(u) for u in U))
    a = is_kfree_mod(S55, B55); ok &= a
    bviol = interior_hit_violations(R4); ok &= (len(bviol) == 0)
    c1 = all(x % B55 in R4 for x in X); c2 = all(u > 0 and in_K(u) for u in U); c3 = prefix_free(U)
    ok &= c1 and c2 and c3
    if verbose:
        print(f"(A) S 4-free mod 55: {a}")
        print(f"(B) interior-hit property of R4: {len(bviol) == 0}")
        print(f"(C) tips have last digit in R4: {c1}; deletions in K\\{{0}}: {c2}; deletions prefix-free: {c3}")
        print(f"(D) box condition, {len(X)} tips, {len(U)} deleted cones:")
    bad = box_check(X, U, verbose); ok &= (len(bad) == 0)
    if brute_N:
        cnt, nel = brute_force_all_aps(X, U, brute_N); ok &= (cnt == 0)
        if verbose:
            print(f"(sanity) all 4-APs inside B ∩ [0, {brute_N}] ({nel} elements): {cnt}")
    HK, gain, tot = certified_sum(X, U)
    if verbose:
        mp.dps = 30
        print(f"H(K+1)   in [{mp.nstr(mp.mpf(HK.a), 22)}, {mp.nstr(mp.mpf(HK.b), 22)}]")
        print(f"net gain in [{mp.nstr(mp.mpf(gain.a), 22)}, {mp.nstr(mp.mpf(gain.b), 22)}]")
        print(f"H(B+1)   in [{mp.nstr(mp.mpf(tot.a), 22)}, {mp.nstr(mp.mpf(tot.b), 22)}]   width {mp.nstr(mp.mpf(tot.b) - mp.mpf(tot.a), 3)}")
        print("ALL CHECKS PASSED" if ok else "*** SOME CHECK FAILED ***")
    return ok, tot


def read_ints(path):
    return [int(v) for v in open(path).read().split()]


# ----------------------------------------------------------------------------------------------------
# search: tip scan (digit DFS) + integer programme
# ----------------------------------------------------------------------------------------------------
if HAVE_NUMBA:
    @nb.njit(cache=True)
    def count_pureK(x, inS, limit):
        """Number of 4-APs with x at index 1 or 2 and the other three terms in K (LSB-first digit DFS)."""
        dig = np.zeros(10, dtype=np.int64); L = 0; t = x
        while t > 0:
            dig[L] = t % 55; t //= 55; L += 1
        cnt = 0
        stack = [(0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)]
        while len(stack) > 0:
            pat, j, s1, s2, s3, nz = stack.pop()
            if j == L:
                if pat == 0:
                    if s1 == 0 and nz == 1: cnt += 1
                else:
                    if s1 == 0 and s2 == 0 and nz == 1: cnt += 1
                if cnt >= limit: return cnt
                continue
            xj = dig[j]
            for dj in range(55):
                if pat == 0:                         # (x-d, x, x+d, x+2d): borrow, carry, carry
                    v = xj - dj - s1; br = 0
                    if v < 0: v += 55; br = 1
                    if not inS[v]: continue
                    v2 = xj + dj + s2
                    if not inS[v2 % 55]: continue
                    v3 = xj + 2 * dj + s3
                    if not inS[v3 % 55]: continue
                    stack.append((0, j + 1, br, v2 // 55, v3 // 55, 1 if (nz or dj) else 0))
                else:                                # (x-2d, x-d, x, x+d): borrow2, borrow1, carry
                    v = xj - 2 * dj - s1; br2 = 0
                    while v < 0: v += 55; br2 += 1
                    if not inS[v]: continue
                    v1 = xj - dj - s2; br1 = 0
                    if v1 < 0: v1 += 55; br1 = 1
                    if not inS[v1]: continue
                    v3 = xj + dj + s3
                    if not inS[v3 % 55]: continue
                    stack.append((1, j + 1, br2, br1, v3 // 55, 1 if (nz or dj) else 0))
        return cnt

    @nb.njit(parallel=True, cache=True)
    def scan_tips(xs, inS, limit):
        out = np.zeros(len(xs), dtype=np.int64)
        for i in nb.prange(len(xs)):
            out[i] = count_pureK(xs[i], inS, limit)
        return out

    @nb.njit(cache=True, nogil=True)
    def _aps_interior(owner, tips):
        out = []
        for x in tips:
            for d in range(1, x + 1):
                if owner[x - d] > -2 and owner[x + d] > -2 and owner[x + 2 * d] > -2:
                    out.append((x - d, x, x + d, x + 2 * d))
            for d in range(1, x // 2 + 1):
                if owner[x - 2 * d] > -2 and owner[x - d] > -2 and owner[x + d] > -2:
                    out.append((x - 2 * d, x - d, x, x + d))
        return out


def cone_weight_float(z, Wf):
    z = np.asarray(z, dtype=np.float64); out = np.zeros_like(z); p = 1.0 / z
    for j in range(len(Wf)):
        out += (-1) ** j * Wf[j] * p; p = p / z
    return out


def build_problem(cand, threads=2):
    """Covering model for a list of candidate tips.
    Variables: z_x (tip x inserted), w_u (cone below u deleted).  One constraint per 4-AP inside K ∪ E(cand) with a
    candidate tip at index 1 or 2:  sum over tips owning a term (1 - z)  +  sum over prefixes u of its K-terms (w_u) >= 1.
    Returns dict(tips, dels, cons, w) with cons = list of (owner indices, deletion-variable indices) and w the objective."""
    from concurrent.futures import ThreadPoolExecutor
    assert HAVE_NUMBA, "the search needs numba"
    cand = sorted(set(int(x) for x in cand))
    N = 3 * max(cand)
    Kpow = kpow_tables(N)
    owner = np.full(N + 1, -2, dtype=np.int32)
    owner[k_bitmap(N)] = -1
    for i, x in enumerate(cand):
        m = 0
        while x * 55 ** m <= N:
            ys = x * 55 ** m + Kpow[m]; owner[ys[ys <= N]] = i; m += 1
    arr = np.array(cand, dtype=np.int64); order = np.argsort(-arr)
    parts = [arr[order[i::threads]] for i in range(threads)]
    with ThreadPoolExecutor(threads) as ex:
        res = list(ex.map(lambda q: _aps_interior(owner, q), parts))
    aps = sorted(set().union(*[set(r) for r in res]))
    dels = sorted({y for ap in aps for y in ap if owner[y] == -1 and y > 0}); didx = {y: i for i, y in enumerate(dels)}
    nt = len(cand); cons = []
    for ap in aps:
        owners = sorted({int(owner[y]) for y in ap if owner[y] >= 0})
        cs = set()
        for y in ap:
            if owner[y] == -1:
                u = y
                while True:                           # y and its prefixes (all in K)
                    if u in didx: cs.add(nt + didx[u])
                    if u < 55: break
                    u //= 55
        cons.append((owners, sorted(cs)))
    mp.dps = 30
    Wf = np.array([float(mp.mpf(w.mid)) for w in cone_moments_iv(J=12)])
    w = np.concatenate([cone_weight_float(np.array(cand, dtype=float), Wf),
                        -cone_weight_float(np.array(dels, dtype=float), Wf) if dels else np.zeros(0)])
    return dict(tips=cand, dels=dels, cons=cons, w=w, nt=nt)


def solve_exact(P, time_limit=300):
    """Integer programme (HiGHS through scipy).  Reliable up to a few hundred tips; returns (X, U, value, dual bound)."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import csr_matrix
    rows, cols, vals, lb = [], [], [], np.zeros(len(P["cons"]))
    for r, (owners, cs) in enumerate(P["cons"]):
        for o in owners:
            rows.append(r); cols.append(o); vals.append(-1.0)
        for c in cs:
            rows.append(r); cols.append(c); vals.append(1.0)
        lb[r] = 1 - len(owners)
    n = len(P["w"]); nt = P["nt"]
    A = csr_matrix((vals, (rows, cols)), shape=(len(P["cons"]), n))
    sol = milp(c=-P["w"], constraints=LinearConstraint(A, lb, np.inf), integrality=np.ones(n), bounds=Bounds(0, 1),
               options={"time_limit": time_limit, "mip_rel_gap": 1e-10})
    z = np.round(sol.x).astype(int)
    X = [P["tips"][i] for i in range(nt) if z[i]]; U = [P["dels"][i - nt] for i in range(nt, n) if z[i]]
    return X, U, -sol.fun, -sol.mip_dual_bound


class LocalSearch:
    """Add / prune / drop local search on the covering model of build_problem."""

    def __init__(self, P, X0=(), U0=()):
        self.P = P; self.nt = P["nt"]; self.n = len(P["w"]); self.w = P["w"]; self.cons = P["cons"]
        tidx = {x: i for i, x in enumerate(P["tips"])}; didx = {u: self.nt + i for i, u in enumerate(P["dels"])}
        self.tip_cons = [[] for _ in range(self.nt)]; self.del_cons = {}
        for ci, (owners, cs) in enumerate(self.cons):
            for o in owners: self.tip_cons[o].append(ci)
            for c in cs: self.del_cons.setdefault(c, []).append(ci)
        self.sel = np.zeros(self.n, dtype=bool)
        for x in X0:
            if x in tidx: self.sel[tidx[x]] = True
        for u in U0:
            if u in didx: self.sel[didx[u]] = True

    def value(self):
        return float(self.w[self.sel].sum())

    def active(self, ci, extra=-1):
        return all(self.sel[o] or o == extra for o in self.cons[ci][0])

    def covered(self, ci, skip=-1):
        return any(c != skip and self.sel[c] for c in self.cons[ci][1])

    def feasible(self):
        return all((not self.active(ci)) or self.covered(ci) for ci in range(len(self.cons)))

    def repair(self):
        """Drop tips until every active constraint is covered (used after a warm start from another pool)."""
        for ci in range(len(self.cons)):
            if self.active(ci) and not self.covered(ci):
                o = min(self.cons[ci][0], key=lambda t: self.w[t]); self.sel[o] = False

    def try_add(self, x):
        need = {ci for ci in self.tip_cons[x] if self.active(ci, extra=x) and not self.covered(ci)}
        chosen = []; cost = 0.0
        while need:
            cnt = {}
            for ci in need:
                cs = self.cons[ci][1]
                if not cs: return None
                for c in cs: cnt.setdefault(c, []).append(ci)
            best = min(cnt, key=lambda c: (-self.w[c]) / len(cnt[c]))
            chosen.append(best); cost += -self.w[best]; need -= set(cnt[best])
            if cost >= self.w[x]: return None
        return self.w[x] - cost, chosen

    def add_pass(self):
        gain = 0.0
        for x in np.argsort(-self.w[:self.nt]):
            if self.sel[x]: continue
            r = self.try_add(int(x))
            if r is not None and r[0] > 1e-13:
                self.sel[x] = True
                for c in r[1]: self.sel[c] = True
                gain += r[0]
        return gain

    def _redundant(self, c):
        return all((not self.active(ci)) or self.covered(ci, skip=c) for ci in self.del_cons.get(int(c), []))

    def prune_pass(self):
        gain = 0.0
        for c in np.flatnonzero(self.sel[self.nt:]) + self.nt:
            if self._redundant(c):
                self.sel[c] = False; gain += -self.w[c]
        return gain

    def drop_pass(self):
        gain = 0.0
        for x in np.argsort(self.w[:self.nt]):
            if not self.sel[x]: continue
            x = int(x)
            cands = {c for ci in self.tip_cons[x] for c in self.cons[ci][1] if self.sel[c]}
            self.sel[x] = False
            removed = []; saved = 0.0
            for c in sorted(cands, key=lambda c: self.w[c]):
                if self._redundant(c):
                    self.sel[c] = False; removed.append(c); saved += -self.w[c]
            if saved > self.w[x] + 1e-13:
                gain += saved - self.w[x]
            else:
                self.sel[x] = True
                for c in removed: self.sel[c] = True
        return gain

    def run(self, rounds=8, verbose=True):
        for r in range(rounds):
            g = self.add_pass() + self.prune_pass() + self.drop_pass()
            if verbose: print(f"  local search round {r}: value {self.value():.10f}")
            if g < 1e-12: break
        return self

    def solution(self):
        X = [self.P["tips"][i] for i in np.flatnonzero(self.sel[:self.nt])]
        U = [self.P["dels"][i] for i in np.flatnonzero(self.sel[self.nt:])]
        Us = set(U); U = [u for u in U if not any((u // 55 ** j) in Us for j in range(1, 9) if u // 55 ** j > 0)]
        return X, U


def search(xmax, cap, start=None, exact_below=0, time_limit=300, verbose=True):
    """Tip scan (digit search) -> pool of tips with at most `cap` blockers in K -> local search.
    start = (X, U) warm start (kept where feasible);  exact_below = z > 0 first solves the sub-pool of tips < z by an
    integer programme and starts from that."""
    inS = np.zeros(55, dtype=np.bool_); inS[list(S55)] = True
    xs = np.array([x for x in range(55, xmax) if x % 55 in R4], dtype=np.int64)
    nK = scan_tips(xs, inS, cap + 1)
    pool = set(int(x) for x in xs[nK <= cap])
    if start: pool |= {int(x) for x in start[0] if x < xmax}
    X0, U0 = start if start else ([], [])
    if exact_below:
        Ps = build_problem([x for x in pool if x < exact_below])
        X0, U0, v, d = solve_exact(Ps, time_limit)
        if verbose: print(f"exact stage: tips < {exact_below}: value {v:.10f}, dual bound {d:.10f}")
    P = build_problem(pool)
    ls = LocalSearch(P, X0, U0); ls.repair(); ls.run(verbose=verbose)
    X, U = ls.solution()
    if verbose:
        print(f"pool {len(P['tips'])} tips, {len(P['cons'])} progressions, {len(P['dels'])} deletion candidates; "
              f"value {ls.value():.10f}; tips {len(X)}, deleted cones {len(U)}; model-feasible: {ls.feasible()}")
    return X, U, ls.value()


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    v = sub.add_parser("verify"); v.add_argument("X"); v.add_argument("U"); v.add_argument("--brute", type=int, default=3_000_000)
    s = sub.add_parser("search"); s.add_argument("--xmax", type=int, default=12_000_000); s.add_argument("--cap", type=int, default=8)
    s.add_argument("--start", nargs=2, metavar=("X", "U")); s.add_argument("--exact-below", type=int, default=0)
    s.add_argument("--time-limit", type=int, default=300); s.add_argument("--out", default="found")
    a = ap.parse_args()
    if a.cmd == "verify":
        ok, _ = verify(read_ints(a.X), read_ints(a.U), brute_N=a.brute)
        sys.exit(0 if ok else 1)
    start = (read_ints(a.start[0]), read_ints(a.start[1])) if a.start else None
    X, U, g = search(a.xmax, a.cap, start=start, exact_below=a.exact_below, time_limit=a.time_limit)
    open(a.out + "_X.txt", "w").write("\n".join(map(str, sorted(X))) + "\n")
    open(a.out + "_U.txt", "w").write("\n".join(map(str, sorted(U))) + "\n")
    ok, _ = verify(X, U)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
