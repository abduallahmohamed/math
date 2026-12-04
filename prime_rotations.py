"""
Corrected version of the "Bi-Prime Twist" rotation idea.

Fix 1  - Cardinal (90-degree) rotations: signed permutations.
         One sign PER AXIS (not one global j). Exactly the 24 rotations of a cube.
Fix 2  - Exact rational rotations: integer quaternions q = a + b i + c j + d k.
         R(q) = (1/N) * integer matrix, N = a^2+b^2+c^2+d^2.
         This is where primes really enter: N factors into primes, and q factors
         into quaternions of prime norm (Hurwitz/Lipschitz arithmetic).
           norm 2 quaternion 1+k  -> 90-degree turn  (the document's "twist")
           norm 5 quaternion 2+k  -> 3-4-5 rotation  (the document's Pythagorean triple)
         Every rotation with entries in Z[1/N] factors into "prime rotations".

All arithmetic is exact (integers / Fractions). Run:  python3 prime_rotations.py
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd, isqrt, cos, sin, radians
import numpy as np

# ---------------------------------------------------------------- Fix 1
class CubeRot:
    """Rotation of the cube: perm[i] = where axis i goes, sign[i] = its sign.
    Matrix M[perm[i], i] = sign[i]. Valid iff det(M) = +1."""
    def __init__(self, perm, sign):
        self.perm, self.sign = tuple(perm), tuple(sign)
    def matrix(self):
        M = np.zeros((3, 3), dtype=int)
        for i in range(3):
            M[self.perm[i], i] = self.sign[i]
        return M
    def apply(self, v):                       # O(1): 3 moves + 3 sign flips, no arithmetic
        out = [0, 0, 0]
        for i in range(3):
            out[self.perm[i]] = self.sign[i] * v[i]
        return out
    def __mul__(self, other):                 # (self after other)
        perm = [self.perm[other.perm[i]] for i in range(3)]
        sign = [self.sign[other.perm[i]] * other.sign[i] for i in range(3)]
        return CubeRot(perm, sign)
    def __eq__(self, o): return (self.perm, self.sign) == (o.perm, o.sign)
    def __hash__(self): return hash((self.perm, self.sign))

def cube_group():
    G = []
    for p in permutations(range(3)):
        for s in product((1, -1), repeat=3):
            r = CubeRot(p, s)
            if round(np.linalg.det(r.matrix())) == 1:
                G.append(r)
    return G

# Quarter turns about X, Y, Z (right-hand rule)
RX = CubeRot((0, 2, 1), (1, 1, -1))   # y->z, z->-y
RY = CubeRot((2, 1, 0), (-1, 1, 1))   # z->x, x->-z
RZ = CubeRot((1, 0, 2), (1, -1, 1))   # x->y, y->-x

# ---------------------------------------------------------------- Fix 2
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2,
            a1*b2 + b1*a2 + c1*d2 - d1*c2,
            a1*c2 - b1*d2 + c1*a2 + d1*b2,
            a1*d2 + b1*c2 - c1*b2 + d1*a2)

def qconj(q): return (q[0], -q[1], -q[2], -q[3])
def qnorm(q): return sum(x * x for x in q)

def qrot(q):
    """Exact rotation matrix (Fractions) of integer quaternion q (Euler-Rodrigues)."""
    a, b, c, d = q; N = qnorm(q)
    M = [[a*a+b*b-c*c-d*d, 2*(b*c-a*d),     2*(b*d+a*c)],
         [2*(b*c+a*d),     a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
         [2*(b*d-a*c),     2*(c*d+a*b),     a*a-b*b-c*c+d*d]]
    return [[Fraction(x, N) for x in row] for row in M]

def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

def quats_of_norm(n):
    out, r = [], isqrt(n)
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            for c in range(-r, r + 1):
                d2 = n - a*a - b*b - c*c
                if d2 < 0: continue
                d = isqrt(d2)
                if d * d == d2:
                    out.append((a, b, c, d))
                    if d: out.append((a, b, c, -d))
    return out

def prime_rotations(p):
    """Distinct rotations from quaternions of norm p (q and -q give the same rotation)."""
    seen = {}
    for q in quats_of_norm(p):
        key = tuple(tuple(r) for r in qrot(q))
        seen.setdefault(key, q)
    return list(seen.values())

def prime_factors(n):
    f, k = [], 2
    while k * k <= n:
        while n % k == 0: f.append(k); n //= k
        k += 1
    if n > 1: f.append(n)
    return f

def factor_quaternion(q):
    """Write primitive odd-norm q as pi_1 * pi_2 * ... * unit, each pi of prime norm."""
    g = gcd(*q); q = tuple(x // g for x in q)
    word = []
    for p in prime_factors(qnorm(q)):
        for pi in quats_of_norm(p):
            t = qmul(qconj(pi), q)
            if all(x % p == 0 for x in t):
                word.append(pi); q = tuple(x // p for x in t); break
        else:
            raise ValueError("no prime factor found (q not primitive / even norm)")
    return word, q          # q is now a unit (norm 1)

# ---------------------------------------------------------------- checks
def true_R(axis, deg):
    t = radians(deg); c, s = cos(t), sin(t)
    return {'X': np.array([[1,0,0],[0,c,-s],[0,s,c]]),
            'Y': np.array([[c,0,s],[0,1,0],[-s,0,c]]),
            'Z': np.array([[c,-s,0],[s,c,0],[0,0,1]])}[axis]

def as_float(M): return np.array([[float(x) for x in row] for row in M])

if __name__ == "__main__":
    print("=== Fix 1: cube rotations (one sign per axis) ===")
    G = cube_group()
    print("group size:", len(G), "(expect 24)")
    print("closed under composition:", all(a * b in set(G) for a in G for b in G))
    for name, r, ax in (("RX", RX, 'X'), ("RY", RY, 'Y'), ("RZ", RZ, 'Z')):
        print(f"{name} matches true 90deg matrix:", np.allclose(r.matrix(), true_R(ax, 90)))
    tests = [((1,0,0), [RZ, RX]), ((3,4,0), [RZ]), ((0,0,5), [RZ]),
             ((1,0,1), [RZ]), ((0,0,5), [RX, RY]), ((0,0,5), [RY, RX])]
    for v, seq in tests:
        out, M = list(v), np.eye(3)
        names = []
        for r in seq:
            out = r.apply(out); M = r.matrix() @ M
            names.append({RX: "X", RY: "Y", RZ: "Z"}[r])
        print(f"  {v} rotate {'-then-'.join(names):9s} -> {tuple(out)}   truth {tuple(int(x) for x in M @ v)}")
    print("non-commutative: RX*RY != RY*RX:", RX * RY != RY * RX)

    print("\n=== Fix 2: primes live in the quaternion norm ===")
    for q, label in (((1,0,0,1), "1+k  (norm 2)"), ((2,0,0,1), "2+k  (norm 5)"),
                     ((3,0,0,2), "3+2k (norm 13)")):
        R = qrot(q)
        print(f"{label}: R =", [[str(x) for x in row] for row in R])
    print("1+k equals true 90deg Z:", np.allclose(as_float(qrot((1,0,0,1))), true_R('Z', 90)))
    print("2+k is the 3-4-5 rotation: R(5,0,0) =",
          [str(sum(r[i] * v for i, v in enumerate((5,0,0)))) for r in qrot((2,0,0,1))])
    for p in (3, 5, 7, 11, 13):
        rs = prime_rotations(p)
        print(f"  prime {p:2d}: {len(rs):2d} basic rotations (theory: 4(p+1) = {4*(p+1)};"
              f" = p+1 = {p+1} up to the 4 half-turns)")

    print("\n=== Unique factorization into prime rotations ===")
    word = [(2,0,0,1), (1,1,1,0), (2,1,0,0), (3,0,2,0), (1,2,1,1)]   # norms 5,3,5,13,7
    q = (1,0,0,0)
    for w in word: q = qmul(q, w)
    R = qrot(q)
    print("composite quaternion", q, "norm", qnorm(q), "=", " * ".join(map(str, prime_factors(qnorm(q)))))
    print("composite rotation denominators:", sorted({x.denominator for row in R for x in row}))
    found, unit = factor_quaternion(q)
    print("recovered prime factors (norms):", [qnorm(f) for f in found], "unit:", unit)
    Rb = [[Fraction(int(i == j)) for j in range(3)] for i in range(3)]
    for f in found: Rb = mat_mul(Rb, qrot(f))
    Rb = mat_mul(Rb, qrot(unit))
    print("product of prime rotations == original, exactly:", Rb == R)
    RRt = mat_mul(R, [list(c) for c in zip(*R)])
    print("R R^T == I exactly:", RRt == [[Fraction(int(i == j)) for j in range(3)] for i in range(3)])

    print("\n=== Honest cost: exact composition grows denominators ===")
    q = (1,0,0,0)
    for n in (1, 10, 100, 1000):
        while qnorm(q) < 5**n: q = qmul(q, (2,0,0,1))
        print(f"  {n:4d} x 3-4-5 turns: denominator 5^{n} has {len(str(qnorm(q)))} digits")
