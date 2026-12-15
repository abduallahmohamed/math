"""Exact checks and constructive one-move search. Run with Python 3.10+."""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled for verification")

# Distinct prime divisors of n-1 for the Lucas primality checks.
FACTORS = {
    10657: [2, 3, 37],
    19319: [2, 13, 743],
    23473: [2, 3, 163],
    38639: [2, 19319],
    77279: [2, 38639],
    114277: [2, 3, 89, 107],
    139721: [2, 5, 7, 499],
    201403: [2, 3, 67, 167],
    259577: [2, 71, 457],
    575479: [2, 3, 10657],
    4471073: [2, 139721],
    6182321: [2, 5, 77279],
    6572441: [2, 5, 7, 23473],
    170883467: [2, 13, 6572441],
    225192641: [2, 5, 149, 4723],
    5166234617: [2, 5651, 114277],
    57718148857: [2, 3, 389, 6182321],
    554424282143: [2, 1231, 225192641],
    663148402765313: [2, 127, 2281, 4471073],
    2221456113208217: [2, 17, 283, 57718148857],
    871377001233621283: [2, 3, 73, 663148402765313],
    93101225704556374471: [2, 3, 5, 11, 127, 2221456113208217],
    788117970292285620205969: [2, 3, 829, 201403, 575479, 170883467],
    10857092536762546165309969: [2, 3, 259577, 871377001233621283],
}


@lru_cache(None)
def certify(n):
    if n < 10000:
        assert n >= 2 and all(n % i for i in range(2, isqrt(n)+1))
        return
    m = n-1
    for q in FACTORS[n]:
        certify(q)
        assert m % q == 0
        while m % q == 0:
            m //= q
    assert m == 1
    assert any(pow(b, n-1, n) == 1 and
               all(pow(b, (n-1)//q, n) != 1 for q in FACTORS[n])
               for b in range(2, 200))


def check(p, f, Q):
    assert f > 0 and Q > 0 and f % 4 == Q % 4 == 3 and p % 4 == 1
    N, M, H = (p+f)//4, (p*Q+1)//4, (f*Q-1)//4
    assert N*N % H == N*M % H == M*M % H == 0
    triple = N, N*M//H, p*M
    assert sum(Fraction(1, v) for v in triple) == Fraction(4, p)
    return triple


def move(p, x, i):
    A = (p+167)//172
    assert p % 172 == 5 and A*A % x == 0 and i in (1, 2)
    H = 43**i*x
    Q, rem = divmod(4*H+1, 167)
    assert rem == 0 and Q % 172 == 103
    f0, Q0 = 339, 103+172*A*A
    N0, M0, H0 = (p+f0)//4, (p*Q0+1)//4, (f0*Q0-1)//4
    assert H0 > N0*N0 and gcd(N0, M0) % 43 == 0
    slope, rem = divmod(Q0-Q, 172)
    assert rem == 0 and slope > 0 and f0-4*43 == 167
    check(p, 167, Q)
    return Q


def witnesses(factors, exponent):
    """One actual divisor for each reachable residue. Keep repeated factors."""
    state = {1: 1}
    for r in factors:
        old = list(state.values())
        for v in old:
            for i in range(1, exponent+1):
                u = v*r**i
                state.setdefault(u % 167, u)
    return state


def solve(p, factors):
    """Use a known factored divisor of A. None indicates an inconclusive test."""
    assert p > 167 and (p+167) % (172*prod(factors)) == 0
    for r in factors:
        certify(r)
    roots = witnesses(factors, 1)
    for b in (10, 157):
        if b in roots:
            return 1, move(p, roots[b]**2, 1)
    squares = witnesses(factors, 2)
    for i, b in [(1, 100), (2, 80)]:
        if b in squares:
            return i, move(p, squares[b], i)
    return None


def residue_checks():
    for q in (43, 167, 79, 241, 101, 2, 3):
        certify(q)
    assert [pow(2, j, 167) for j in (83, 48, 56)] == [1, 3, 100]
    assert pow(2, 28, 167) in (10, 157)
    assert [(-pow(4*43**j, -1, 167)) % 167 for j in range(3)] == [125, 100, 80]
    assert [i for i in range(167) if (172*i*i+1) % 167 == 0] == [10, 157]

    def length(v):
        return abs((v+41) % 83-41)
    costs = [length(k)+length(48*k) for k in range(1, 83)]
    assert costs[:10] == [36, 15, 25, 30, 14, 45, 11, 39, 26, 28]
    assert min(costs) == 11
    S = set(witnesses([2, 3]+[79]*18+[241]*52, 1))
    assert set(range(1, 167))-(S | {167-r for r in S}) == {10, 157}
    B = {(i+48*j) % 83 for i in range(3) for j in range(3)}
    assert len(B) == 9

    def arc(d, n):
        return {(b+d*i) % 83 for b in B for i in range(n+1)}
    short = [(d, len(arc(d, 32))) for d in range(1, 42) if len(arc(d, 32)) < 83]
    assert short == [(6, 77), (7, 67), (12, 55), (24, 81), (33, 61), (35, 73), (41, 63)]
    assert {v*pow(12, -1, 83) % 83 for v in arc(12, 31)} == set(range(54))
    assert {r for r in range(1, 167) if r*r % 167 in
            (pow(2, 12, 167), pow(2, -12, 167))} == {60, 64, 103, 107}
    assert pow(2, 6, 167) == 64 and pow(2, -6, 167) == 107
    assert 103**3*9 % 167 == 60**3*6 % 167 == 80
    U = set(witnesses([2, 3]+[101]*33+[43]*20, 2))
    assert set(range(1, 167))-U == {80, 100, 125}
    print("Residue checks passed. Short arcs", short)
    print("Boundary misses for 72 and 55 active factors", [10, 157], sorted(set(range(1, 167))-U))


D, w = 9419588158802421600, 9287809763412198769
P = 97*D
a = w+D*((4-w)*pow(D, -1, 97) % 97)


def reduction():
    p = 788117970292285620205969
    L = 956387204105370657668848800
    certify(p)
    assert p % P == a and gcd(p, L) == 1 and L % P == L % (172*177) == 0
    assert all(L % (172*u) == 0 for u in (10, 157))
    assert [(p+167)//172 % u for u in (10, 157)] == [8, 114]
    rows = []
    for t in range(1, 178):
        v = 172*t*t+1
        for b in range(1, isqrt(v)+1):
            if v % b:
                continue
            for f in {b, v//b}:
                if f % 172 == 167 and (p+f) % gcd(L, 172*t) == 0:
                    rows.append((t, f, v//f))
    assert rows == [(177, 167, 32267)]
    assert solve(p, [3, 59]) == (1, 32267)
    assert solve(p, [2, 3]) is None
    print("Minimum on progression (t, f, Q)", rows[0])


def isolation():
    p = 10857092536762546165309969
    certify(p)
    assert p % P == a
    Q = move(p, 678**2, 1)
    assert Q == 473447
    x, y, z = check(p, 167, Q)
    F = 4*y-p
    assert F > p and check(p, F, Q) == (y, x, z)
    check(p, 183, 3)
    s = [93101225704556374471]
    t = [2, 3, 113]
    T = [11, 1399, 5166234617, 554424282143]
    for b, n, factors, want in [(167, x, t+s, [Q]), (F, y, T+s, [Q]),
                                 (Q, (p*Q+1)//4, t+T, [167, F])]:
        factors = [43]+factors
        assert prod(factors) == n
        hs = [1]
        for r in factors:
            certify(r)
            hs = [h*r**i for h in hs for i in range(3)]
        out = sorted((4*h+1)//b for h in hs if (4*h+1) % b == 0)
        assert out == want
        print("Fixed label", b, "divisors", len(hs), "neighbors", out)


def prime_power_certificate(n, q, exponent, base):
    """Force all prime factors to be 1 mod F, then exclude two factors."""
    certify(q)
    F = q**exponent
    assert 1 < n < F**3 and (n-1) % F == 0
    assert pow(base, n-1, n) == 1
    assert gcd(pow(base, (n-1)//q, n)-1, n) == 1
    quotient, remainder = divmod((n-1)//F, F)
    assert remainder > 0
    delta = remainder**2-4*quotient
    assert delta < 0 or isqrt(delta)**2 != delta
    assert delta % (7 if base == 17 else 8) == 5


def sharp_primes():
    for factors, b, h, k, base in [
        ([101]*33+[43]*20, 380, 110, 8507, 17),
        ([79]*18+[241]*52, 392, 63, 37525, 7),
    ]:
        B, G = 129*prod(factors), 167*11**h
        z = 1+G*((21-B)*pow(B*G, -1, 2**b) % 2**b + k*2**b)
        p = 8*B*z-167
        prime_power_certificate(z, 11, h, 2)
        prime_power_certificate(p, 2, b+3, base)
        assert z % 167 == 1 and p > 167
        active = [2, 3]+factors
        for r in active:
            certify(r)
            assert r % 167 not in (0, 1, 166)
        assert p == 172*prod(active)*z-167
        if len(active) == 55:
            # Test every H dividing (43 A)^2 directly, including all powers of 43.
            assert 125 not in witnesses([43]+active+[z], 2)
        else:
            assert len(active) == 72
            assert {10, 157}.isdisjoint(witnesses(active+[z], 1))
        print("Certified boundary prime with", len(active), "active factors,", p.bit_length(), "bits")


def positive_control():
    # A partial factorization of a genuine input. No need to factor the rest.
    factors = [2, 3]+[103]*34+[227]*20
    U = 172*prod(factors)
    g = gcd(U, P)
    b = a+P*((-(a+167)//g)*pow(P//g, -1, U//g) % (U//g))
    L = P*(U//g)
    v = 47**85
    p = b+L*((1-b)*pow(L, -1, v) % v+74*v)
    assert p % P == a and (p+167) % U == 0
    # Every prime divisor of p has order of 2 divisible by v, hence exceeds sqrt(p).
    certify(47)
    assert (p-1) % v == 0 and v*v > p > 1 and pow(2, p-1, p) == 1
    assert gcd(pow(2, (p-1)//47, p)-1, p) == 1
    assert 100 not in witnesses(factors, 2)
    assert move(p, 9*103**3, 2) == 435546587
    i, Q = solve(p, factors)
    assert i == 2
    print("Certified", len(str(p)), "digit prime. One move with i =", i, "to Q =", Q)


if __name__ == "__main__":
    residue_checks()
    sharp_primes()
    reduction()
    isolation()
    positive_control()
