"""Exact depth for numbers of ANY size (Python big integers), fast enough for depth limits in the millions.
depth(n) = smallest s = A+B, gcd(A,B)=1, with some E | s and n = -E (mod 4AB).
Idea: 4AB | n+E means A and B are (coprime) divisors of n+E.  For every a <= S the shifts E with a | n+E form one arithmetic
progression, so all (E, divisor) pairs with E <= S are listed in about S*ln(S)/4 steps instead of S^2/2 trials.
A divisor a is 'admissible' at E when a | n+E (a odd) or 4a | n+E (a even), which is exactly what 4AB | n+E needs."""
import numpy as np
from math import gcd
def _mods(n, m):                                   # n mod m for a vector of small moduli m (int64), n a Python int
    r = np.zeros(len(m), np.int64); limbs = []
    while n: limbs.append(n & 0xFFFFFF); n >>= 24
    for l in reversed(limbs): r = (r * (1 << 24) + l) % m
    return r
def depth_upto(n, S):
    """smallest depth <= S, or 0 if there is none"""
    assert n % 4 == 1
    a = np.arange(2, S + 1, dtype=np.int64); odd = (a & 1) == 1; ma = np.where(odd, a, 4 * a)
    e0 = (-_mods(n, ma)) % ma
    j = ((3 - e0) * (a % 4)) % 4
    e = np.where(odd, e0 + a * j, e0); ok = odd | (e0 % 4 == 3); per = 4 * a
    a, e, per = a[ok], e[ok], per[ok]
    best = 0
    m1 = (e <= a + 1) & (e > 0); c = a[m1][(a[m1] + 1) % e[m1] == 0]          # A = 1, B = a
    if c.size: best = int(c.min()) + 1
    lim = best if best else S                                                   # only pairs that can beat the current best
    Es = []; As = []; k = 0
    while True:
        Ek = e + per * k; m = Ek <= lim
        if not m.any(): break
        Es.append(Ek[m]); As.append(a[m]); k += 1
        if k > 64:                                                              # remaining progressions belong to small a only
            small = per <= lim // 64 + 1
            for ai, ei, pi in zip(a[small], e[small], per[small]):
                t = np.arange(ei + pi * k, lim + 1, pi, dtype=np.int64)
                if t.size: Es.append(t); As.append(np.full(t.size, ai))
            break
    if not Es: return best
    E = np.concatenate(Es); A = np.concatenate(As); o = np.lexsort((A, E)); E, A = E[o], A[o]
    cut = np.flatnonzero(np.diff(E)) + 1; starts = np.concatenate([[0], cut]); ends = np.concatenate([cut, [len(E)]])
    for s0, s1 in zip(starts, ends):
        if s1 - s0 < 2: continue
        Ev = int(E[s0]); d = A[s0:s1]
        if best and int(d[0]) + int(d[1]) >= best: continue
        for i in range(len(d) - 1):
            x = int(d[i])
            if best and 2 * x + 1 >= best: break
            for y in d[i + 1:]:
                y = int(y); s = x + y
                if best and s >= best: break
                if s % Ev == 0 and s <= S and gcd(x, y) == 1: best = s; break
    return best if best and best <= S else 0
def depth(n, S0=4000, Smax=64_000_000):
    S = S0
    while S <= Smax:
        d = depth_upto(n, S)
        if d: return d
        S *= 4
    return 0
if __name__ == "__main__":
    import time
    d = np.load('model/data.npz'); rng = np.random.default_rng(3)
    idx = np.concatenate([rng.choice(np.nonzero(d['slice'] == s)[0], k, replace=False) for s, k in ((0, 300), (1, 300), (2, 500), (3, 500))])
    hard = np.nonzero(d['slice'] >= 2)[0]; idx = np.concatenate([idx, hard[np.argsort(-d['depth'][hard])[:40]]])
    t = time.time(); bad = 0
    for i in idx:
        got = depth(int(d['n'][i])); bad += got != int(d['depth'][i])
        if got != int(d['depth'][i]) and bad <= 5: print("MISMATCH", int(d['n'][i]), got, int(d['depth'][i]))
    print(f"validation against the C labeler: {len(idx)} numbers (incl. the 40 deepest, up to depth {int(d['depth'][hard].max())}), mismatches: {bad}   [{time.time()-t:.0f}s]")
