#!/usr/bin/env python3
"""Deterministic Lean/C/Python differential-testing corpus (seed 20261204).

    python3 gen_corpus.py                 # writes crosscheck_corpus.txt
    python3 gen_corpus.py --expect FILE   # writes the expected output lines, computed
                                          # with Python big integers (third oracle)

Corpus lines (inputs only):
    Q a b c d                 -> Lean prints  Q a b c d | N <qnorm> | M <rotInt, 9 entries>
    P a b c d e f g h         -> Lean prints  P a b c d * e f g h | R <qmul> | N <qnorm> | H ok

Contents (counts printed to stderr):
  * the 108 fixed boundary cases of v1.1 (68 Q, 40 P)
  * 14 exact-limit cases: N == INT64_MAX exactly, and products with N(p) N(q) == INT64_MAX
  * Q, random, 1000 each in magnitude bands |c| <= 10, 1e3, 1e6, 2^31, and 1000 "near
    2^31.5": random directions scaled so N is within about +-3e-9 relative of
    INT64_MAX (roughly half above, half below), plus single components around
    3037000499 = floor(sqrt(INT64_MAX))
  * Q, all integer quaternions of prime norm p for every prime p <= 100 (8(p+1) each for odd p, 24 for p = 2)
  * P, random pairs, 500 each in bands 10, 1e3, 1e6, 2^31 - 1; 500 pairs whose product
    norm is within +-1e-6 relative of INT64_MAX (the checked-multiply limit)
  * prime words: 1500 words of length 2..4 of prime-norm quaternions (p <= 100):
    one P line per multiplication (prefix * next factor) and one Q line for the product
All inputs fit in int64; every product norm is < 2^128 (so C can print it exactly
with unsigned __int128).
"""
import random, sys
from math import isqrt

MAX = 2**63 - 1
SEED = 20261204


def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)


def N(q): return sum(x*x for x in q)


def rotInt(q):
    a, b, c, d = q
    return [a*a + b*b - c*c - d*d, 2*(b*c - a*d), 2*(b*d + a*c),
            2*(b*c + a*d), a*a - b*b + c*c - d*d, 2*(c*d - a*b),
            2*(b*d - a*c), 2*(c*d + a*b), a*a - b*b - c*c + d*d]


def fixed_cases():
    """The 108 v1.1 boundary cases (same generator, same seed)."""
    Q, P = [], []
    Q += [(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,1,1),(-1,2,-3,4),
          (2,0,0,1),(3,0,0,2),(1,1,0,0),(1,0,1,0),(1,0,0,1),(-65,26,18,-40),(939,92,183,275)]
    rnd = random.Random(20261204)
    for lim, cnt in ((1000,20),(10**6,10),(10**9,10)):
        Q += [tuple(rnd.randint(-lim,lim) for _ in range(4)) for _ in range(cnt)]
    a = isqrt(MAX); Q += [(a,0,0,0),(a+1,0,0,0),(-a,0,0,0)]
    rem = MAX-a*a; b = isqrt(rem); rem2 = rem-b*b; c = isqrt(rem2); rem3 = rem2-c*c; d = isqrt(rem3)
    Q += [(a,b,c,d),(a,b,c,d+1),(a,-b,c,-d-1)]
    Q += [(2**31,2**31,0,0),(2**31,2**31-1,0,0),(-2**31,-2**31,1,0)]
    e = isqrt(MAX//4); Q += [(e,e,e,e),(e+1,e,e,e),(-e,e,-e,e)]
    Q += [(2**32,0,0,0),(3*10**9,3*10**9,3*10**9,3*10**9)]
    P += [((2,0,0,1),(2,0,0,1)),((1,1,0,0),(1,0,1,0)),((1,0,1,0),(1,1,0,0)),((3,0,0,2),(2,0,0,1)),
          ((1,1,1,0),(2,1,0,0)),((-65,26,18,-40),(1,2,1,1)),((0,0,0,0),(5,-7,3,2))]
    for lim, cnt in ((1000,10),(10**4,5),(10**6,5)):
        P += [(tuple(rnd.randint(-lim,lim) for _ in range(4)),tuple(rnd.randint(-lim,lim) for _ in range(4))) for _ in range(cnt)]
    g = (2,0,0,1); pw = [(1,0,0,0)]
    for i in range(28): pw.append(qmul(pw[-1], g))
    P += [(pw[26],g),(pw[27],g)]
    P += [((a,0,0,0),(1,0,0,0)),((a,0,0,0),(1,1,0,0)),((a,0,0,0),(-1,0,0,0))]
    s = isqrt(MAX//5); P += [((2,0,0,1),(s,0,0,0)),((2,0,0,1),(s+1,0,0,0)),((2,0,0,1),(0,s,0,0))]
    s2 = isqrt(MAX//13); P += [((3,0,0,2),(s2,1,0,0)),((3,0,0,2),(s2+1,0,0,0))]
    P += [((2*10**9,2*10**9,0,0),(2*10**9,2*10**9,0,0))]
    P += [((2**31,0,0,0),(2**31,0,0,0)),((2**31-1,0,0,0),(2**31,0,0,0))]
    return Q, P


def quats_of_norm(n):
    out, r = [], isqrt(n)
    for a in range(-r, r+1):
        for b in range(-r, r+1):
            for c in range(-r, r+1):
                d2 = n - a*a - b*b - c*c
                if d2 < 0: continue
                d = isqrt(d2)
                if d*d == d2:
                    out.append((a, b, c, d))
                    if d: out.append((a, b, c, -d))
    return out


def primes(n): return [p for p in range(2, n+1) if all(p % k for k in range(2, isqrt(p)+1))]


def scaled_dir(rnd, target_norm_sq):
    """integer quaternion with N close to target: random direction, scaled, rounded"""
    while True:
        u = [rnd.gauss(0, 1) for _ in range(4)]
        n = sum(x*x for x in u) ** 0.5
        if n > 1e-3: break
    s = (target_norm_sq ** 0.5) / n
    return tuple(int(round(x*s)) for x in u)


def build():
    rnd = random.Random(SEED)
    lines, counts = [], {}
    def addQ(q, tag): lines.append(("Q", q)); counts[tag] = counts.get(tag, 0) + 1
    def addP(p, q, tag): lines.append(("P", p, q)); counts[tag] = counts.get(tag, 0) + 1
    FQ, FP = fixed_cases()
    for q in FQ: addQ(q, "Q fixed boundary (v1.1)")
    for p, q in FP: addP(p, q, "P fixed boundary (v1.1)")
    # exact-limit cases: N == INT64_MAX exactly, and products with N(p) N(q) == INT64_MAX
    # exactly (INT64_MAX = 7^2 * 73 * 127 * 337 * 92737 * 649657); added in v1.2 after
    # mutation testing showed an off-by-one (> vs >=) in the checked multiply survived.
    QMAX = (2737858237, 1280216078, 297573727, 990745)
    assert N(QMAX) == MAX
    addQ(QMAX, "Q/P exact INT64_MAX limit"); addQ(QMAX[:3] + (QMAX[3] + 1,), "Q/P exact INT64_MAX limit")
    for k, small, big in ((7, (2, 1, 1, 1), (1058390888, 133410820, 423832124, 1090259)),
                          (49, (6, 3, 2, 0), (363180939, 18325818, 236633553, 643367)),
                          (73, (8, 3, 0, 0), (257551622, 10127767, 244767619, 982435)),
                          (127, (11, 2, 1, 1), (190787587, 97612070, 163390564, 693326))):
        assert N(small) == k and N(small) * N(big) == MAX
        addP(small, big, "Q/P exact INT64_MAX limit"); addP(big, small, "Q/P exact INT64_MAX limit")
        bigp = big[:3] + (big[3] + 1,)
        addP(small, bigp, "Q/P exact INT64_MAX limit")
    for lim, tag in ((10, "<=10"), (10**3, "<=1e3"), (10**6, "<=1e6"), (2**31, "<=2^31")):
        for _ in range(1000): addQ(tuple(rnd.randint(-lim, lim) for _ in range(4)), f"Q random {tag}")
    for i in range(1000):
        if i % 4 == 3:
            a = isqrt(MAX) + rnd.randint(-3, 3)
            q = [0, 0, 0, 0]; q[rnd.randrange(4)] = a * rnd.choice((1, -1))
            if rnd.random() < 0.5: q[(q.index(next(x for x in q if x)) + 1) % 4] = rnd.randint(-3, 3)
            addQ(tuple(q), "Q near 2^31.5 (N ~ INT64_MAX)")
        else:
            addQ(scaled_dir(rnd, MAX * (1 + rnd.uniform(-3e-9, 3e-9))), "Q near 2^31.5 (N ~ INT64_MAX)")
    PR = primes(100)
    byp = {p: quats_of_norm(p) for p in PR}
    for p in PR:
        for q in byp[p]: addQ(q, "Q prime norm p<=100 (all)")
    for lim, tag in ((10, "<=10"), (10**3, "<=1e3"), (10**6, "<=1e6"), (2**31 - 1, "<=2^31-1")):
        for _ in range(500):
            addP(tuple(rnd.randint(-lim, lim) for _ in range(4)), tuple(rnd.randint(-lim, lim) for _ in range(4)), f"P random {tag}")
    for _ in range(500):
        p = tuple(rnd.randint(-1000, 1000) for _ in range(4))
        if N(p) == 0: p = (1, 0, 0, 0)
        q = scaled_dir(rnd, MAX / N(p) * (1 + rnd.uniform(-1e-6, 1e-6)))
        addP(p, q, "P near checked-mul limit (N(p)N(q) ~ INT64_MAX)")
    for _ in range(1500):
        L = rnd.randint(2, 4)
        word = [rnd.choice(byp[rnd.choice(PR)]) for _ in range(L)]
        acc = word[0]
        for f in word[1:]:
            addP(acc, f, "P prime word step (len 2..4)")
            acc = qmul(acc, f)
        addQ(acc, "Q prime word product (len 2..4)")
    for l in lines:
        for q in l[1:]:
            assert all(-2**63 <= x < 2**63 for x in q)
        if l[0] == "P": assert N(qmul(l[1], l[2])) < 2**128
    return lines, counts


def s4(q): return " ".join(str(x) for x in q)


def expect_line(l):
    if l[0] == "Q":
        q = l[1]
        return f"Q {s4(q)} | N {N(q)} | M {' '.join(str(x) for x in rotInt(q))}"
    p, q = l[1], l[2]; r = qmul(p, q)
    return f"P {s4(p)} * {s4(q)} | R {s4(r)} | N {N(r)} | H ok"


def main():
    lines, counts = build()
    if len(sys.argv) > 2 and sys.argv[1] == "--expect":
        with open(sys.argv[2], "w") as f:
            for l in lines: f.write(expect_line(l) + "\n")
        return
    with open("crosscheck_corpus.txt", "w") as f:
        for l in lines:
            f.write(("Q " + s4(l[1])) if l[0] == "Q" else ("P " + s4(l[1]) + " " + s4(l[2])))
            f.write("\n")
    over = sum(1 for l in lines if (N(l[1]) if l[0] == "Q" else N(qmul(l[1], l[2]))) > MAX)
    for k, v in counts.items(): print(f"  {v:6d}  {k}", file=sys.stderr)
    print(f"  total {len(lines)} cases; {over} have N beyond INT64_MAX", file=sys.stderr)


if __name__ == "__main__":
    main()
