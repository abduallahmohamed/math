"""Exact local tests and identity controls. Run with Python 3.10+ and SymPy."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
from sympy import divisors, factorint, primerange
from sympy.ntheory.modular import crt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# (residue at 71, base, modulus, lift, expected (sign, e, discriminant, content))
CASES = [
    (46, 5081766147649, 7983155260080, 7,
     [(1, 3, -1359, 1), (1, 11, 20401, 15), (-1, 1, 27881, 49)]),
    (17, 102116456139889, 231511502542320, 5,
     [(1, 1, -61199, 1421), (1, 33, 25841, 1), (-1, 1, 27881, 98)]),
]


def avoiding(polys, prime):
    # Coefficients ordered constant first.
    return next((i for i in range(prime) if all(
        sum(c * i**k for k, c in enumerate(poly)) % prime for poly in polys)), None)


def check_lift(label, base, G, z, expected):
    P, T = map(int, crt([G**4, 263**2], [base + z*G, 1]))
    assert P % 840 == 289 and P % 71 == label and T % (840*71) == 0
    assert (P+1) % 680 == 170 and T % 680 == 0
    polys = set()

    def linear(a, c, h):
        assert (a*P + c) % h == a*T % h == 0
        poly = ((a*P + c)//h, a*T//h)
        assert gcd(*poly) == 1
        polys.add(poly)

    for triple in [(1, 0, 1), (1, 23, 24), (2, 3, 77), (23, 1, 312)]:
        linear(*triple)
    split_forms = set()
    pairs = 0
    for a in range(1, 19):
        for c in range(1, 18//a + 1):
            if gcd(a, c) > 1:
                continue
            pairs += 1
            W = a*P+c
            h = gcd(W, T)
            linear(a, c, h)
            assert T % (4*a*c) == (a*T//h) % (4*a*c) == 0
            for d in divisors(h):
                assert (P+d) % (4*a*c) and (P+W//d) % (4*a*c)
    assert pairs == 47
    for q in (3, 11, 35, 171):
        for a, c in ((1, q), (q, 1)):
            W = (a*P+c)//4
            h = gcd(W, T)
            linear(a, c, 4*h)
            if q in (3, 11) or (q == 171 and a == 1):
                split_forms.add((W//h, a*T//(4*h)))
            if q == 171 and a == 1:
                assert 4*h == 340
            assert a*T % (4*h*q) == 0
            assert all((4*d*(W//h)**i+1) % q
                       for d in divisors(h*h) for i in range(3))

    rows = []
    R, step = (P+1)//170, T//170
    for sign, h in [(1, 132), (-1, 2)]:
        A = 170*sign - 1
        linear(1, -A, 170*h)
        split_forms.add(((P-A)//(170*h), T//(170*h)))
        assert (R-sign) % h == step % (4*h) == 0
        for e in divisors(h):
            q, b = e*((R-sign)//h), e*(step//h)
            if q % 4 != 3:
                continue
            L = 170*h//e
            assert (P, T) == (L*q+A, L*b)
            delta = A*A - 4*L
            assert delta < 0 or isqrt(delta)**2 != delta
            assert A > 0 or (L+1) % (-A)
            # Recover the quadratic by finite differences, then compare coefficients.
            M = [((P+i*T)*(q+i*b)+1)//4 for i in range(4)]
            u = (M[2]-2*M[1]+M[0])//2
            v = M[1]-M[0]-u
            assert M[3] == M[0]+3*v+9*u
            assert (4*u, 4*v, 4*M[0]) == (T*b, T*q+P*b, P*q+1)
            m = gcd(u, v, M[0])
            assert 16*(v*v-4*u*M[0]) == b*b*delta
            assert q+b > 20*m*m
            rows.append((sign, e, delta, m))
            polys.add((M[0]//m, v//m, u//m))
    assert rows == expected
    assert len(split_forms) == 6 and split_forms <= polys
    assert (P, T) not in split_forms
    print(label, 'distinct residuals for split test', len(split_forms))
    degree = sum(len(f)-1 for f in polys)
    assert len(polys) == 58 and degree == 61
    assert all(gcd(*f) == 1 and f[-1] > 0 for f in polys)
    residues = [(p, avoiding(polys, p)) for p in primerange(2, degree+1)]
    assert all(r is not None for _, r in residues)
    print(label, 'rows', rows)
    print(label, 'local witnesses', residues)


def controls():
    # These small inputs check the algebra, not the density bound or prime conjectures.
    assert avoiding([(0, 1), (1, 1)], 2) is None
    assert avoiding([(0, 1), (2, 1)], 2) == 1
    roots = [(f, f*(171-f)//170) for f in range(3, 171, 4)
             if f*(171-f) % 170 == 0]
    assert roots == [(35, 28), (51, 36)]
    assert all(k % 4 == 0 for _, k in roots)
    print('exceptional templates (f, (R+1)/Q)', roots)
    # Both templates really can occur without R = 1 mod 4.
    for f, k in roots:
        Q = 3
        p = 170*k*Q - 171
        assert (p+f)**2 % (4*(f*Q-1)) == 0 and p % 4 == 1
    # Removing the transfer exception admits an entire linear progression.
    for k in (0, 1, 43):
        f, Q = 23+84*k, 511
        R = 514*f-1
        p = 170*R-1
        assert p == 2009569+7339920*k and p % 840 == 289 and R % 4 == 1
        assert (R+1) % f == 0 and p+f == 171*(f*Q-1)
        assert p+171 == f*(171*Q-1)
    signs = set()
    for p in range(5, 801, 4):
        for f in range(3, p+1, 4):
            N = (p+f)//4
            for H in divisors(N*N):
                Q, r = divmod(4*H+1, f)
                if r or Q < 3:
                    continue
                Y = N*N//H
                # Squarefree kernel of H. No coprimality of a and c is assumed.
                a = prod(int(l)**(t//2) for l, t in factorint(H).items())
                g, c = H//(a*a), N//(H//a)
                assert H == g*a*a and N == g*a*c and Y == g*c*c
                assert f*Q == 4*g*a*a+1 and p*Q+1 == 4*g*a*(c*Q-a)
                for A in (169, -171):
                    if (p-A) % f == 0:
                        assert (c+A*a) % f == (4*g*c*c+A*A) % f == 0
                    if p <= A or (p-A) % Q:
                        continue
                    L = (p-A)//Q
                    assert (c*f-a*L)*(c*Q-a) == a*a*L + a*c*A + c*c
                    assert (g*(2*a-c*Q)**2+1+A*Q) % (Q*Q) == 0
                    U = (p+f)//2-Y*Q
                    b = Y-L
                    assert U*U == Y*(b*Q*Q-A*Q-1)
                    assert (Y*(2*b*Q-A))**2-4*Y*b*U**2 == Y*Y*(A*A+4*b)
                    signs.add((b > 0)-(b < 0))
    assert signs == {-1, 0, 1}
    print('conic controls', sorted(signs))
    # Each power of X below is checked using exact rational arithmetic.
    limit = F(9997, 10000)
    lo, hi = F(499, 1000), F(501, 1000)
    assert max((F(1,2)+1+lo)/2, 1+lo-F(1,2)) <= limit
    assert max((F(10003, 10000)+F(999, 1000))/2, 2-F(10003, 10000)) <= limit
    assert max((F(496, 1000)+1+hi)/2, F(2001, 1000)-2*hi) <= limit
    h = F(1, 40)
    assert 5*F(102, 100)+20*h < 6 and F(102, 100)+31*h < 2
    assert F(502, 499) < F(102, 100)
    assert 2*F(501, 1000)+F(6, 1000)-F(499, 1000)*h < F(9997, 10000)
    print('determinant and central range exponents passed')


def shared_controls():
    full = large = 0
    for p in range(5, 801, 4):
        # Enumerate the smaller first label, then restore both orientations.
        for small in range(3, p+1, 4):
            for h in divisors(((p+small)//4)**2):
                Q, r = divmod(4*h+1, small)
                if r or Q < 3:
                    continue
                M = (p*Q+1)//4
                assert M*M % h == 0
                for H in {h, M*M//h}:
                    f, r = divmod(4*H+1, Q)
                    assert not r and f % 4 == 3
                    N = (p+f)//4
                    Y, r = divmod(N*N, H)
                    assert not r
                    u = gcd(f, p*p-1)
                    v = f//u
                    other, r = divmod(4*Y+1, u)
                    assert not r and (4*Y+1) % u == (4*H+1) % u == 0
                    assert u*v*(Q*other-v) == 2*p*v+Q*v+other+(p*p-1)//u
                    assert Q*other > v
                    if f > p:
                        large += 1
                        assert Q*other < 16*v
                    if u == f:
                        full += 1
                        assert other % 4 == 3 and 2*f <= p+1
    assert full == 889 and large > 0
    print('shared-part controls, fully shared and f > p respectively', full, large)
    for p in (337, 1466929):
        assert all(p % d for d in range(2, isqrt(p)+1))
        labels = [f for f in divisors(p*p-1) if f % 4 == 3]
        pairs = [(f, H) for f in labels for H in divisors(((p+f)//4)**2)]
        hits = [(f, (4*H+1)//f) for f, H in pairs if (4*H+1) % f == 0]
        print(p, 'shared labels', len(labels), 'pairs tested', len(pairs), 'hits', len(hits))
        if p == 337:
            assert (3, 23) in hits
            assert (p+5) % 3 == (5*p+1) % 3 == (p+3) % 20 == 0
            continue
        assert len(labels) == 48 and len(pairs) == 2586 and not hits
        R = 8629
        assert p == 170*R-1 and p % 840 == 289 and p % 71 == 69
        assert R % 4 == 1 and all(R % d for d in range(2, isqrt(R)+1))
        f, Q, a, c = 11, 3479, 3, 115
        assert (a*p+c) % f == (p+f) % (4*a*c) == 0 and (c*p+a) % f
        N, M, H = (p+f)//4, (p*Q+1)//4, (f*Q-1)//4
        assert H*c == N*a and N*M % H == 0
        assert F(4,p) == F(1,N) + F(1,N*M//H) + F(1,p*M)
        print(p, 'unrestricted hit', (f, Q))


if __name__ == '__main__':
    for case in CASES:
        check_lift(*case)
    controls()
    shared_controls()
