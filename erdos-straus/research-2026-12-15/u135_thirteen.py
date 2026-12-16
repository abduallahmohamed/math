"""Exact period lifts by 13 through level four at x=7, w=4,7.

The four polynomial templates are those of the 09:22 and 14:36 checkpoint.
No assertion that every successful label must be polynomial.
"""
from math import gcd, prod
from sympy import divisors, factorint, jacobi_symbol, sqrt_mod
from m71_uniform import scan
from least43gap import check, info, step

D = 2453760
B = D // 4
bases = (676921, 1767481)
linear = {6: 2, 5: 5, 8: 8, 11: 20, 2: 32, 7: 50}
left = {3, 4, 9, 10, 12}
assert set(linear) == set(range(1, 13)) - left - {1}
assert left | {1} == {i*i % 13 for i in range(1, 13)}


def root(h):
    """Least positive t with h|t²."""
    return prod(p**((e+1)//2) for p, e in factorint(h).items())


def replay(p, f, H, r):
    Q, rem = divmod(4*H+1, f)
    assert rem == 0 and H % r == 0
    check(p, f, Q)
    start = (f+4*r, Q+4*r)
    assert info(p, *start)[3] > 0 and step(p, start, r, 1) == (f, Q)


def strict_linear(f, c, h):
    """N=c*z, H=h*z. Start with r the least prime of h."""
    r = min(factorint(h))
    F = f+4*r
    # f*H0=F*h*z+r*(f*F+1), N0=c*z+r.
    # If H0|N0² then H0|(c*f*H0-F*h*N0)²=K².
    K = r*(c*(f*F+1)-F*h)
    assert K > 0
    for H0 in divisors(K*K):
        z, rem = divmod(f*H0-r*(f*F+1), F*h)
        if rem or z <= 0 or (4*h*z+1) % f:
            continue
        p = 4*c*z-f
        if p % D in bases:
            assert (c*z+r)**2 % H0
    return r


def strict_fixed(p, period, f, H):
    assert period % (4*root(H)) == (p+f) % (4*root(H)) == 0
    r = min(factorint(H))
    Q, rem = divmod(4*H+1, f)
    assert rem == 0
    H0 = ((f+4*r)*(Q+4*r)-1)//4
    # No lift in this progression can solve the proposed predecessor.
    assert ((p+f)//4+r) % gcd(root(H0), period//4)
    return r


def template_classes(base, j):
    """New residue classes at exact power R=13^j. Lower levels inherited."""
    R = 13**j
    out = set()

    # Constant H with root(H) using the full 13-power.
    for d in divisors(B*B):
        t = root(d)
        for H in (d*R**2, d*R**2//13):
            for f in divisors(4*H+1):
                if (base+f) % (4*t) == 0:
                    out.add(-f % R)

    # Q constant, H/M in lowest terms. Interchanging its numerator
    # and denominator preserves the test Q|aR+b.
    for n in divisors(B):
        for a in divisors(n):
            b = n//a
            if gcd(a, b) != 1:
                continue
            for Q in divisors(a*R+b):
                if (base*Q+1) % (4*n) == 0:
                    out.add(-pow(Q, -1, R) % R)

    # f constant. The full 13-power occurs either in f or in the
    # forced content of N, never both, because p is a unit at 13.
    for t in divisors(D//256):
        if t % 4 != 3:
            continue
        f = t*R
        c = gcd((base+f)//4, B)
        for h in divisors(c*c):
            if (base*h+c) % t == 0:
                out.add(-c*pow(h, -1, R) % R)
            if (base*base+4*h) % t == 0:
                out.update(sqrt_mod(-4*h, R, all_roots=True))
        c = gcd((base+t)//4, B)*R
        for h in divisors(c*c):
            if (base*h+c) % t == 0 or (base*base+4*h) % t == 0:
                out.add(-t % R)
                break
    return out


def row39():
    # For remaining c, p has sign + at 39. The signed ratios of
    # the forced factors 40 and 20 are the kernel and kernel minus 25.
    K = {x for x in range(39) if jacobi_symbol(x, 39) == 1}
    for i, wish in [(3, K), (2, K-{25})]:
        ratios = {pow(2, e, 39)*pow(5, j, 39) % 39
                  for e in range(-i, i+1) for j in (-1, 0, 1)}
        assert ratios == wish
    for a in bases:
        assert D % 160 == 0 and (a+39) % 160 == (39*a+1) % 80 == 0
    assert all(jacobi_symbol(c+13*((1-c) % 3), 39) == 1 for c in left)
    # To miss M39 a negative in W=M39/20 must be -25=14.
    # Multiplying by any positive entry must still give 14.
    assert 14*14 % 39 == 1 and pow(80, -1, 39) == 20
    assert {x for x in K if 14*x % 39 == 14} == {1}
    print('row 39 kernel', sorted(K), '20 misses 25 alone, W mod 39 = 20')


row39()
for base in bases:
    assert (base % 256, base % 5, base % 71) == (57, 1, 7)
    assert scan(base, D) == ([], [], [])
    print('w', base % 27)
    for j in range(1, 5):
        R = 13**j
        expected = {}
        if j == 1:
            expected = {c: (39, 40, h) for c, h in linear.items()}
            expected[1] = (4679, 0, 184304640)
        if j == 2:
            expected[152] = (11999, 10, 100)
        if j == 4:
            expected[25132] = (174795, 0, 57916881191)
            expected[28142] = (419, 0, 334135853025)
            if base % 27 == 7:
                expected[23728] = (331483799, 0, 211107031941195)
        hits = {x for x in template_classes(base, j)
                if j == 1 or x % 13 in left}
        if j >= 3:
            hits = {x for x in hits if x % 169 != 152}
        assert hits == set(expected), (j, hits, expected)
        print('level', j, 'new classes', sorted(hits))
        for x, (f, c, h) in sorted(expected.items()):
            p = base+D*((x-base)*pow(D, -1, R) % R)
            L = D*R
            if c:
                assert c*c % h == 0 and (p+f) % (4*c) == L % (4*c*f) == 0
                assert (p*h+c) % f == 0
                r = strict_linear(f, c, h)
            else:
                r = strict_fixed(p, L, f, h)
            for u in (p, p+L):
                H = h*((u+f)//(4*c)) if c else h
                replay(u, f, H, r)
            print(' ', x, 'f', f, 'content', c, 'h', h, 'slope 1 prime', r)
