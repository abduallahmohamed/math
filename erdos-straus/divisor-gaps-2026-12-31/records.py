"""Standalone integer certificates for three individual rows. Python >= 3.9.
Run python3 -B records.py and compare stdout with records.txt. No primality
library, probabilistic test, search, or assumption of the conjecture is used.
"""
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("Run without -O")


def trial(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def lucas(n, factors, bases):
    """Prime support of n-1 has already been proved by the caller."""
    rest = n - 1
    assert n > 2 and factors
    for r in factors:
        assert r > 1 and rest % r == 0
        while rest % r == 0:
            rest //= r
    assert rest == 1
    missing = set(factors)
    for a in bases:
        assert pow(a, n - 1, n) == 1
        missing = {r for r in missing if pow(a, (n - 1) // r, n) == 1}
    # Each full prime power in n-1 divides the order of some unit.
    # Thus n-1 divides phi(n), forcing primality.
    assert not missing


def prime61():
    certificates = [
        (650135715841, 11, [2, 3, 5, 13, 29, 2339]),
        (64719163, 3, [2, 3, 44389]),
        (30736683768613, 2, [2, 3, 19, 2083, 64719163]),
        (4624215518105544101288501614621, 10,
         [2, 3, 5, 17, 29, 879287, 5784319, 30736683768613]),
        (3239979430189520530427559293634903800824135461044950891, 2,
         [2, 3, 5, 279641, 42821, 650135715841, 4624215518105544101288501614621]),
        (4404453957235075725227467524241637306070736338828194600832529, 7,
         [2, 3, 127, 223, 3239979430189520530427559293634903800824135461044950891]),
    ]
    proven = set()
    for n, a, factors in certificates:
        assert all(r in proven or (r < 10**7 and trial(r)) for r in factors)
        lucas(n, factors, [a])
        proven.add(n)
    return certificates[-1][0]


def least_nonresidue(p, nu):
    # p = 1 mod 8, so 2 is a square. For odd primes r < p, reciprocity
    # gives (r/p) = (p/r). A least positive nonresidue must be prime.
    assert p % 8 == 1 and 2 < nu < p and trial(nu)
    for r in range(3, nu, 2):
        if trial(r):
            assert pow(p, r // 2, r) == 1
    assert pow(nu, p // 2, p) == p - 1


def row(label, p, n, m, z, s, D, K, nu):
    assert p > 1 and p % 24 == 1 and 0 < n <= m and z > 0
    assert gcd(p, n*m) == 1 and 4*z == p*s + 1
    Z = p*z
    assert 4*n*m*Z == p*(n*m + n*Z + m*Z)
    assert 4*n*m*(Z+1) != p*(n*m + (n+m)*(Z+1))
    assert D == gcd(n, m, Z)
    # In these examples D is odd and D/K is an exact square.
    assert K % 2 and all(K % (d*d) for d in range(2, isqrt(K)+1))
    assert D == K * isqrt(D//K)**2
    if nu is not None:
        least_nonresidue(p, nu)
        assert nu <= K
    print(label)
    print("P mod 840 =", p % 840, "D =", D, "K =", K,
          "nu =", nu if nu is not None else "inapplicable")
    print("decimal digits P, n, m, Pz =", *(len(str(t)) for t in (p,n,m,Z)))
    for name, t in zip(("P", "n", "m", "Pz"), (p,n,m,Z)):
        print(name, "=", t)
    print()


def equality(b, j, expected_prime=None):
    y, c = 7*b-4, 6*b-5
    x = {0: 1, 1: b}
    for i in range(1, j+1):
        x[i+1] = (7*y-2)*x[i] - 2*c - x[i-1]
    for i in range(0, j-1, -1):
        x[i-1] = (7*y-2)*x[i] - 2*c - x[i+1]
    p, R = x[j]+c, x[j]//4
    assert 4*R == x[j] and R > 0 and 6*y == 7*c+11
    assert (p+x[j-1]) % 4 == (p+x[j+1]) % 4 == 0
    n, m = sorted((p+x[h])//4 for h in (j-1,j+1))
    s = 7*R
    z = (p*s+1)//4
    assert n*m == y*z and n+m == y*s
    if expected_prime is not None:
        assert p == expected_prime
        kind, nu = "certified prime", 7
    else:
        assert pow(2, p-1, p) != 1
        kind, nu = "composite (Fermat witness 2)", None
    row(f"K equality, b={b}, j={j}, c={c}, {kind}", p,n,m,z,s,y,y,nu)


def adversarial():
    p = 1 + 60*lcm(*range(1,1230))
    lucas(p, [r for r in range(2,1230) if trial(r)], [2,3,1237])
    q, H = 251, 9*1499
    z = (p*q+1)//4
    n = (z+H)//q
    m = n*z//H
    assert n*q == z+H and m*H == n*z
    row("Separate C64 adversarial example, certified prime", p,n,m,z,q,H,1499,1237)


if __name__ == "__main__":
    equality(579, 14, prime61())
    equality(1191, -58)
    adversarial()
