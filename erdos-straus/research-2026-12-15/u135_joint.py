"""All admissible Q dividing N_71 N_135 at the first sharp U witness."""
from math import gcd, prod
from sympy import divisors, factorint
from shared13 import cert
from monotone_seed import check

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

p = 17495197890075668281
U, V = (p + 135) // 4544, (p + 71) // 384
assert p == 4544*U - 135 == 384*V - 71
assert U == 137**5 * 79777 and V == 45560411172072053
for t in (p, 2, 3, 71, 137, 79777, V):
    cert(t)
assert all(t % 4 == 1 for t in (137, 79777, V))

product = ((p + 71)//4) * ((p + 135)//4)
assert product == 2**9 * 3 * 71 * U * V
labels = [q for q in divisors(product) if q % 4 == 3]
assert labels == sorted(c*d for c in [3, 71] for d in divisors(U*V))
assert len(labels) == 48
print("p", p, "U", U, "V", V)
wins = []
for Q in labels:
    M = (p*Q + 1)//4
    assert 4*M == p*Q + 1
    powers = sorted((int(t), int(a)) for t, a in factorint(M).items())
    assert prod(t**a for t, a in powers) == M
    residues = {1}
    for t, a in powers:
        cert(t)
        assert a >= 1
        choices = {pow(t, i, Q) for i in range(2*a + 1)}
        residues = {r*c % Q for r in residues for c in choices}
    # Every H | M^2 occurs. The target is equivalent to Q | 4H+1.
    hit = (-pow(4, -1, Q)) % Q in residues
    print("Q", Q, "M factors", powers, "residues", len(residues), "hit", hit)
    if hit:
        wins.append(Q)
        assert Q == 3 and gcd(Q, U*V) == 1
        H = next(t for t, _ in powers if (4*t + 1) % Q == 0)
        f = (4*H + 1)//Q
        assert M*M % H == 0 and 4*H + 1 == f*Q
        print("f", f, "H", H, "denominators", check(p, f, Q))
assert wins == [3]
print("admissible", len(labels), "misses", len(labels)-len(wins), "winning Q", wins)
